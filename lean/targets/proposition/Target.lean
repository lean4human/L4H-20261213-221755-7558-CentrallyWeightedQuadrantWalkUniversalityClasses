import Mathlib

open scoped BigOperators

private abbrev Step := ℤ × ℤ
private abbrev Point := ℝ × ℝ

private def smallSteps (S : Finset Step) : Prop :=
  ∀ s ∈ S, s ≠ (0, 0) ∧ -1 ≤ s.1 ∧ s.1 ≤ 1 ∧ -1 ≤ s.2 ∧ s.2 ≤ 1

private def nonsingular (S : Finset Step) : Prop :=
  ∀ u v : ℝ, u ≠ 0 ∨ v ≠ 0 →
    ∃ s ∈ S, u * (s.1 : ℝ) + v * (s.2 : ℝ) < 0

private def positivePoint (p : Point) : Prop :=
  0 < p.1 ∧ 0 < p.2

private noncomputable def xSlice (S : Finset Step) (i : ℤ) (y : ℝ) : ℝ :=
  ∑ s ∈ S.filter (fun s => s.1 = i), y ^ s.2

private noncomputable def ySlice (S : Finset Step) (j : ℤ) (x : ℝ) : ℝ :=
  ∑ s ∈ S.filter (fun s => s.2 = j), x ^ s.1

private noncomputable def reflectX (S : Finset Step) (p : Point) : Point :=
  (xSlice S (-1) p.2 / (p.1 * xSlice S 1 p.2), p.2)

private noncomputable def reflectY (S : Finset Step) (p : Point) : Point :=
  (p.1, ySlice S (-1) p.1 / (p.2 * ySlice S 1 p.1))

private noncomputable def kernelRotation (S : Finset Step) : Point → Point :=
  reflectY S ∘ reflectX S

private noncomputable def signedOrbitSum (S : Finset Step) (m : ℕ) (p : Point) : ℝ :=
  ∑ k ∈ Finset.range m,
    let q := ((kernelRotation S)^[k]) p
    let r := reflectX S q
    q.1 * q.2 - r.1 * r.2

/-- Agreement on the positive quadrant tests identities of the kernel's rational maps. -/
private def finiteNonzeroOrbit (S : Finset Step) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    (∀ p : Point, positivePoint p → ((kernelRotation S)^[m]) p = p) ∧
    (∃ p : Point, positivePoint p ∧ signedOrbitSum S m p ≠ 0)

private noncomputable def centralWeight (a b β : ℝ) (s : Step) : ℝ :=
  β * a ^ s.1 * b ^ s.2

private noncomputable def moment (S : Finset Step) (w factor : Step → ℝ) (p : Point) : ℝ :=
  ∑ s ∈ S, w s * p.1 ^ s.1 * p.2 ^ s.2 * factor s

private noncomputable def inventory (S : Finset Step) (w : Step → ℝ) (p : Point) : ℝ :=
  moment S w (fun _ => 1) p

/-- The logarithmic gradient has the same coordinate signs as the ordinary gradient. -/
private noncomputable def logGradient (S : Finset Step) (w : Step → ℝ) (p : Point) : Point :=
  (moment S w (fun s => (s.1 : ℝ)) p, moment S w (fun s => (s.2 : ℝ)) p)

/-- At the positive critical point, the normalized logarithmic Hessian gives (39). -/
private noncomputable def coneExponent (S : Finset Step) (w : Step → ℝ) (p : Point) : ℝ :=
  let xx := moment S w (fun s => (s.1 : ℝ) ^ (2 : ℕ)) p
  let yy := moment S w (fun s => (s.2 : ℝ) ^ (2 : ℕ)) p
  let xy := moment S w (fun s => (s.1 : ℝ) * (s.2 : ℝ)) p
  Real.pi / Real.arccos (-(xy / Real.sqrt (xx * yy)))

private def inMinimizationCone (p : Point) : Prop :=
  1 ≤ p.1 ∧ 1 ≤ p.2

private noncomputable def walkTotal (S : Finset Step) (w : Step → ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ f : Fin n → {s : Step // s ∈ S},
    let vertices := (List.ofFn f).scanl
      (fun (p : Step) s => (p.1 + s.val.1, p.2 + s.val.2)) (0, 0)
    if ∀ p ∈ vertices, 0 ≤ p.1 ∧ 0 ≤ p.2 then
      ∏ k : Fin n, w (f k).val
    else 0

/-- The exponential growth and critical power allow bounded positive periodic factors. -/
private def hasGrowth (q : ℕ → ℝ) (ρ α : ℝ) : Prop :=
  0 < ρ ∧ ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      lower * (ρ ^ n * Real.rpow (n : ℝ) (-α)) ≤ q n ∧
      q n ≤ upper * (ρ ^ n * Real.rpow (n : ℝ) (-α))

private def tableThree (S : Finset Step) (w : Step → ℝ) (critical minimum : Point) : Prop :=
  let gradient := logGradient S w minimum
  let corner := minimum = (1, 1)
  let edge := (minimum.1 = 1 ∧ 1 < minimum.2) ∨ (1 < minimum.1 ∧ minimum.2 = 1)
  let interior := 1 < minimum.1 ∧ 1 < minimum.2
  let zero := gradient = (0, 0)
  let onePositive := (gradient.1 = 0 ∧ 0 < gradient.2) ∨
    (0 < gradient.1 ∧ gradient.2 = 0)
  let twoPositive := 0 < gradient.1 ∧ 0 < gradient.2
  let p₁ := coneExponent S w critical
  let growth := hasGrowth (walkTotal S w) (inventory S w minimum)
  (corner ∧ zero ∧ growth (p₁ / 2)) ∨             -- balanced
  (corner ∧ onePositive ∧ growth (1 / 2)) ∨        -- axial
  (corner ∧ twoPositive ∧ growth 0) ∨             -- free
  (edge ∧ zero ∧ growth (p₁ / 2 + 1)) ∨           -- transitional
  (edge ∧ onePositive ∧ growth (3 / 2)) ∨         -- directed
  (interior ∧ zero ∧ growth (p₁ + 1))             -- reluctant

def wishpool_target_prop : Prop :=
  ∀ S : Finset Step, smallSteps S → nonsingular S → finiteNonzeroOrbit S →
    ∀ a b β : ℝ, 0 < a → 0 < b → 0 < β →
      let w := centralWeight a b β
      ∃ critical minimum : Point,
        positivePoint critical ∧ logGradient S w critical = (0, 0) ∧
        inMinimizationCone minimum ∧
        (∀ p : Point, inMinimizationCone p → inventory S w minimum ≤ inventory S w p) ∧
        tableThree S w critical minimum

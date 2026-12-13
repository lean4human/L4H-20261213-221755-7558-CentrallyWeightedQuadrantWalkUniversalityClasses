# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Universality classes of centrally weighted small-step quadrant walks

## Original statement

    For every one of the 19 small-step quadrant models with a finite kernel group and a nonzero orbit sum, and for every positive central weighting, prove that the total weight $q_n$ of length-$n$ walks from the origin to any point of the quadrant has the exponential growth and critical exponent given by Conjecture 27 and Table 3.
    
    Let $P=(x^*,y^*)$ be the minimum point of the weighted inventory $I$ on $[1,\infty)^2$, and put $\rho=I(P)$. Write $(g_x,g_y)=\nabla I(P)$. The six cases specify the exponent $\alpha$ in $q_n\asymp \rho^n n^{-\alpha}$, where $\asymp$ means two-sided bounds by positive constant multiples for all sufficiently large $n$.
    
    - Balanced. At $P=(1,1)$ with $g_x=g_y=0$, the exponent is $p_1/2$.
    - Axial. At $P=(1,1)$ with one gradient coordinate zero and the other positive, the exponent is $1/2$.
    - Free. At $P=(1,1)$ with both gradient coordinates positive, the exponent is $0$.
    - Transitional. When exactly one coordinate of $P$ equals $1$ and $g_x=g_y=0$, the exponent is $p_1/2+1$.
    - Directed. When exactly one coordinate of $P$ equals $1$ and one gradient coordinate is zero while the other is positive, the exponent is $3/2$.
    - Reluctant. When both coordinates of $P$ exceed $1$ and $g_x=g_y=0$, the exponent is $p_1+1$.
    
    Here $p_1=\pi/\arccos(-c)$, where $c=I_{xy}(x_s,y_s)/\sqrt{I_{xx}(x_s,y_s)I_{yy}(x_s,y_s)}$ at the unique positive critical point $(x_s,y_s)$ of $I$.
    
    At the corner the growth rate is $I(1,1)$. For the transitional and reluctant cases it is $I(x_s,y_s)$. In the directed case it equals the smaller of the minima of $I$ on the two boundary rays of $[1,\infty)^2$.

## Source or original work

    Julien Courtiel, Stephen Melczer, Marni Mishna, and Kilian Raschel, Weighted Lattice Walks and Universality Classes, arXiv version two, 2017. Printed page 35, Section 6.3, Conjecture 29. The classification is given in Section 6.2, Conjecture 27 and Table 3, on pages 33–35.

## Definitions and assumptions

    The step set $S$ consists of nonzero integer vectors in $\{-1,0,1\}^2$. It is nonsingular, so it is contained in no closed half-plane through the origin. The count of 19 identifies step sets up to interchanging the two coordinates.
    
    For $i,j\in\{-1,1\}$ let $A_i(y)=\sum_{(i,v)\in S}y^v$ and $B_j(x)=\sum_{(u,j)\in S}x^u$. The kernel involutions of the unweighted model are $\phi(x,y)=(A_{-1}(y)/(xA_1(y)),y)$ and $\psi(x,y)=(x,B_{-1}(x)/(yB_1(x)))$. Put $\tau=\psi\circ\phi$. The kernel group is finite when some positive power $\tau^m$ is the identity. For such an $m$, the nonzero orbit sum condition means that $\sum_{k=0}^{m-1}[(xy)\circ\tau^k-(xy)\circ\phi\circ\tau^k]$ is nonzero as a rational function, where $xy$ denotes the function $(x,y)\mapsto xy$. Any multiple of the least period scales this sum by a positive integer.
    
    A central weighting gives equal products to walks with the same length, starting point, and endpoint. For a nonsingular step set, Theorem 13 parametrizes the positive central weightings by $w_{u,v}=\beta a^u b^v$ with $a,b,\beta>0$. The weighted inventory is $I(x,y)=\sum_{(u,v)\in S}w_{u,v}x^u y^v$. Every vertex of a walk counted in $q_n$ belongs to $\mathbb{Z}_{\ge 0}^2$, and its weight is the product of its step weights.

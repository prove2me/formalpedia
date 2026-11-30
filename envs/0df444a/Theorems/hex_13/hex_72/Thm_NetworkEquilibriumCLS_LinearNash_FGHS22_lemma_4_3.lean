-- Prove2me | Theorems.hex_13.hex_72.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:44.3688+00:00
-- url     : https://prove2.me/theorems/1372ff0a-4c87-571a-bb7d-7f173da210e8
-- title:
--   Lemma 4.3: every 0.01-KKT point lies in a solution region
-- statement:
--   Let $((S,P),C)$ be a valid abstract instance of Either-Solution(End-of-Line, Iter) with $2^n$ End-of-Line vertices and $2^m$ Iter vertices. Valid means: $S,P$ map $[2^n]$ to itself, $C$ maps $[2^m]$ to itself, $P(1)=1\ne S(1)$, and $C(1)>1$. Let $f:[0,N]^2\to\mathbb R$, with $N=2^n\cdot 2^{m+4}$, be the function of the FGHS22 grid construction: the bicubic interpolation of the colour/arrow data on $\{0,\dots,N\}^2$.
--
--   Let $\varepsilon = 0.01$ and let $(x,y)\in[0,N]^2$ be an $\varepsilon$-KKT point of $f$ for minimisation on $[0,N]^2$ (in the $\ell_\infty$ form):
--   $$x>0\Rightarrow \partial_x f(x,y)\le\varepsilon,\qquad x<N\Rightarrow \partial_x f(x,y)\ge-\varepsilon,$$
--   and likewise for $y$. Then the small square $[X,X+1]\times[Y,Y+1]$ of the grid that contains $(x,y)$ lies in a solution region. Here $X=\min(\lfloor x\rfloor, N-1)$ and $Y=\min(\lfloor y\rfloor, N-1)$. The solution regions are:
--
--   1. a big square $B(v,v)$ where $v$ is a source or sink of the preprocessed End-of-Line instance, or $v=1$ has no successor; or
--   2. a medium square $M(u,u)$ of a PLS-Labyrinth, where $C'(u)>u$ and $C'(C'(u))=C'(u)$.
--
--   This is the correctness lemma of the reduction proving that KKT on the unit square is PPAD $\cap$ PLS-hard. The region of the square determines a solution of the End-of-Line or Iter instance.
--
--   **Formalization Note.** The conclusion is stated for the small square selected by `cellIdx`, which is stronger than membership of the point $(x,y)$ in a closed region, and directly yields the decoder of the reduction.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Lemma 4.3, Section 4.3 (p. 42), with the construction of Section 4.1

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
theorem lemma_4_3 (I : AbsInst) (hI : I.Valid) (x y : ℝ)
    (hx0 : 0 ≤ x) (hxN : x ≤ I.N) (hy0 : 0 ≤ y) (hyN : y ≤ I.N)
    (hx1 : 0 < x → gridFx I.gridD I.N x y ≤ 1 / 100)
    (hx2 : x < I.N → -(1 / 100) ≤ gridFx I.gridD I.N x y)
    (hy1 : 0 < y → gridFy I.gridD I.N x y ≤ 1 / 100)
    (hy2 : y < I.N → -(1 / 100) ≤ gridFy I.gridD I.N x y) :
    I.CellInRegion (cellIdx I.N x) (cellIdx I.N y) := by sorry
end NetworkEquilibriumCLS.LinearNash.FGHS22

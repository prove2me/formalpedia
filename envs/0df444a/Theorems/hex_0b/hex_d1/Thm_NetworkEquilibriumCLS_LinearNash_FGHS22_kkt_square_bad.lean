-- Prove2me | Theorems.hex_0b.hex_d1.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_kkt_square_bad
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.kkt_square_bad
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:42:27.955219+00:00
-- url     : https://prove2.me/theorems/0bd11bbc-cc70-44b1-a03e-be336b20db4b
-- title:
--   An interior $\varepsilon$-KKT point lies in a small square that is not good (FGHS22 §4.3–4.4)
-- statement:
--   Let $F$ be the bicubic grid interpolation of corner data $D$ on $\{0,\dots,N\}^2$ ($N\ge1$), and let $\hat f(x)=F(Nx)/N$ be its rescaling to $[0,1]^2$, so that $\nabla\hat f(x)=\nabla F(Nx)$. Let $\varepsilon\le\tfrac1{100}$ and let $z\in[0,1]^2$ be an $\varepsilon$-KKT point of $\hat f$.
--
--   1. For every $u\in[0,N]$, the clamped cell index $i=\max(0,\min(N-1,\lfloor u\rfloor))$ satisfies $0\le i\le N-1$ and $0\le u-i\le1$. So the point $Nz$ lies in the closed small square with lower-left corner $(i,j)=(\mathrm{cellIdx}(Nz_1),\mathrm{cellIdx}(Nz_2))$, at local coordinates in $[0,1]^2$.
--   2. If $z$ lies in the open square $(0,1)^2$, then that small square is not *good*: there is a point of it (namely $Nz$) where both partial derivatives of its interpolant have absolute value at most $\tfrac1{100}$.
--
--   This connects Lemma 4.3 of FGHS22, which states that every small square outside the solution regions is good, to the KKT solutions of the rescaled instance: an interior KKT point must lie in a square that is not good, hence in a solution region.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Lemma 4.3 and §4.4 (rescaling and the location of KKT points), pp. 41–45

import Mathlib
import Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem kkt_square_bad (D : ℤ → ℤ → Corner) (N : ℕ) (hN : 1 ≤ N) (z : Fin 2 → ℝ) (ε : ℝ)
    (hε : ε ≤ 1 / 100)
    (hk : BoxSigns (fun i : Fin 2 => if i = 0 then gridFx D N (N * z 0) (N * z 1)
      else gridFy D N (N * z 0) (N * z 1)) z ε) :
    (∀ u : ℝ, 0 ≤ u → u ≤ N → 0 ≤ cellIdx N u ∧ cellIdx N u ≤ (N : ℤ) - 1 ∧
      0 ≤ u - cellIdx N u ∧ u - cellIdx N u ≤ 1) ∧
    (0 < z 0 → z 0 < 1 → 0 < z 1 → z 1 < 1 →
      ¬ (gridSq D (cellIdx N (N * z 0)) (cellIdx N (N * z 1))).Good) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22

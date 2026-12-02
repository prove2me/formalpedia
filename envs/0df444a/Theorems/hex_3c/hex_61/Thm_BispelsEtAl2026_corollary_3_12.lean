-- Prove2me | Theorems.hex_3c.hex_61.Thm_BispelsEtAl2026_corollary_3_12
-- name    : BispelsEtAl2026.corollary_3_12
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:40:07.348068+00:00
-- url     : https://prove2.me/theorems/3c61a1c7-3548-502e-a940-8b3936239ae5
-- title:
--   Infinitely many $b$-repunit Sierpiński numbers
-- statement:
--   Let $b>2$ with $b \bmod 641\in\{1,147,265,378\}$ and $b\not\equiv1\pmod5$. Then infinitely many $b$-repunits $1_b^{(t)}=(b^t-1)/(b-1)$ are Sierpiński numbers.
--
--   Here the $b$-repinteger $k_b^{(t)}=k\,(b^{\ell t}-1)/(b^\ell-1)$ with $\ell=\lfloor\log_b k\rfloor+1$ is $k$ written $t$ times in base $b$; a Sierpiński (Riesel) number is an odd $k$ with $k\cdot2^n+1$ ($k\cdot2^n-1$) composite for every positive $n$.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 p. 7, Corollary 3.12.

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Data.Set.Finite.Basic

open BispelsEtAl2026

namespace BispelsEtAl2026
theorem corollary_3_12 (b : ℕ) (hb : 2 < b)
    (h641 : b % 641 = 1 ∨ b % 641 = 147 ∨ b % 641 = 265 ∨ b % 641 = 378) (h5 : b % 5 ≠ 1) :
    {N : ℕ | ∃ t : ℕ, 0 < t ∧ N = repinteger b 1 t ∧ IsSierpinski N}.Infinite := by sorry
end BispelsEtAl2026

-- Prove2me | Theorems.hex_12.hex_15.Thm_BispelsEtAl2026_corollary_3_14
-- name    : BispelsEtAl2026.corollary_3_14
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:40:17.084475+00:00
-- url     : https://prove2.me/theorems/1215c2d6-2ed1-506f-a56c-3b6f05606650
-- title:
--   Infinitely many $b$-repunit Riesel numbers
-- statement:
--   Let $b\equiv16518444216571\pmod{18446744073709551615}$ (the modulus is $2^{64}-1$). Then infinitely many $b$-repunits $1_b^{(t)}$ are Riesel numbers.
--
--   Here the $b$-repinteger $k_b^{(t)}=k\,(b^{\ell t}-1)/(b^\ell-1)$ with $\ell=\lfloor\log_b k\rfloor+1$ is $k$ written $t$ times in base $b$; a Sierpiński (Riesel) number is an odd $k$ with $k\cdot2^n+1$ ($k\cdot2^n-1$) composite for every positive $n$.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 p. 8, Corollary 3.14.

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Data.Set.Finite.Basic

open BispelsEtAl2026

namespace BispelsEtAl2026
theorem corollary_3_14 (b : ℕ) (hb : b % 18446744073709551615 = 16518444216571) :
    {N : ℕ | ∃ t : ℕ, 0 < t ∧ N = repinteger b 1 t ∧ IsRiesel N}.Infinite := by sorry
end BispelsEtAl2026

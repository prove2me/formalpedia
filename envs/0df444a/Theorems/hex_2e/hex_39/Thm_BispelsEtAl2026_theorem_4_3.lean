-- Prove2me | Theorems.hex_2e.hex_39.Thm_BispelsEtAl2026_theorem_4_3
-- name    : BispelsEtAl2026.theorem_4_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:40:25.771434+00:00
-- url     : https://prove2.me/theorems/2e398850-35d7-5cc0-ae1d-ed82748e23ee
-- title:
--   The two-digit-block repdigit 659 (base 2) is a Sierpiński number
-- statement:
--   For every $t$ with $t\equiv131$ or $t\equiv1361\pmod{2730}$, the $2$-repstring $659_2^{(2;t)}=659\,(2^{12t}-1)/(2^{12}-1)$ (the binary block of $659$ written $t$ times with two zeros between copies) is a Sierpiński number.
--
--   **Formalization Note** `repstring b k z t` $=k\,(b^{(z+\ell)t}-1)/(b^{z+\ell}-1)$.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 p. 9, Theorem 4.3.

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Data.Set.Finite.Basic

open BispelsEtAl2026

namespace BispelsEtAl2026
theorem theorem_4_3 (t : ℕ) (ht : t % 2730 = 131 ∨ t % 2730 = 1361) :
    IsSierpinski (repstring 2 659 2 t) := by sorry
end BispelsEtAl2026

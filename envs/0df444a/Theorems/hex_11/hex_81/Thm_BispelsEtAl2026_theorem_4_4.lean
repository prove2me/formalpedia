-- Prove2me | Theorems.hex_11.hex_81.Thm_BispelsEtAl2026_theorem_4_4
-- name    : BispelsEtAl2026.theorem_4_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:40:34.388683+00:00
-- url     : https://prove2.me/theorems/11811a71-f650-5e24-96b2-3bbae8244682
-- title:
--   The two-digit-block repdigit 659 (base 2) is a Riesel number
-- statement:
--   For every $t$ with $t\equiv1369$ or $t\equiv2599\pmod{2730}$, the $2$-repstring $659_2^{(2;t)}$ is a Riesel number.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 p. 9, Theorem 4.4.

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Data.Set.Finite.Basic

open BispelsEtAl2026

namespace BispelsEtAl2026
theorem theorem_4_4 (t : ℕ) (ht : t % 2730 = 1369 ∨ t % 2730 = 2599) :
    IsRiesel (repstring 2 659 2 t) := by sorry
end BispelsEtAl2026

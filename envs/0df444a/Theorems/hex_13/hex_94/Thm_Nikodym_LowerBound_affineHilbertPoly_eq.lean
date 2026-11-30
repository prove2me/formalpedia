-- Prove2me | Theorems.hex_13.hex_94.Thm_Nikodym_LowerBound_affineHilbertPoly_eq
-- name    : Nikodym.LowerBound.affineHilbertPoly_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:25:51.553444+00:00
-- url     : https://prove2.me/theorems/13948c9c-d706-52fa-b87f-a4badaa1abcf
-- title:
--   Lower Bound: affine Hilbert Poly eq
-- statement:
--   Blueprint A03: the affine Hilbert polynomial is determined by the Hilbert function.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L225-L227
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L225-L227

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.affineHilbertPoly_eq (I : Ideal (MvPolynomial (Fin d) K)) {p : Polynomial ℚ}
    (hp : ∀ᶠ t : ℕ in atTop, (hilbert I t : ℚ) = p.eval (t : ℚ)) : affineHilbertPoly I = p := by sorry

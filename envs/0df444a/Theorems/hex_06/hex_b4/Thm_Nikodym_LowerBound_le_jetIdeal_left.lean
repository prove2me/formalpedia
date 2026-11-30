-- Prove2me | Theorems.hex_06.hex_b4.Thm_Nikodym_LowerBound_le_jetIdeal_left
-- name    : Nikodym.LowerBound.le_jetIdeal_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:17:57.384476+00:00
-- url     : https://prove2.me/theorems/06b42ff2-eec2-50c9-9638-63dd4a84f589
-- title:
--   Lower Bound: le jet Ideal left
-- statement:
--   The Lower Bound construction uses the le jet Ideal left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L298-L298
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L298-L298

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)

theorem Nikodym.LowerBound.le_jetIdeal_left : I ≤ jetIdeal I x r := by sorry

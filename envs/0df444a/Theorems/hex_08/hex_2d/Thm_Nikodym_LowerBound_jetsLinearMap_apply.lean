-- Prove2me | Theorems.hex_08.hex_2d.Thm_Nikodym_LowerBound_jetsLinearMap_apply
-- name    : Nikodym.LowerBound.jetsLinearMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:29:38.614088+00:00
-- url     : https://prove2.me/theorems/082dccdc-d9bc-521d-9552-103bd1f7836a
-- title:
--   Lower Bound: jets Linear Map apply
-- statement:
--   The Lower Bound construction uses the jets Linear Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L136-L138
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L136-L138

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} (I : Ideal (MvPolynomial (Fin d) K)) (x : ι → Fin d → K) (r : ℕ)

theorem Nikodym.LowerBound.jetsLinearMap_apply (f : MvPolynomial (Fin d) K) (i : ι) :
    jetsLinearMap I x r f i = Ideal.Quotient.mk (jetIdeal I (x i) r) f := by sorry

attribute [defeq] Nikodym.LowerBound.jetsLinearMap_apply

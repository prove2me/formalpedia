-- Prove2me | Theorems.hex_22.hex_ee.Thm_APFPaper5_K2_holdScore_id
-- name    : APFPaper5.K2.holdScore_id
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T19:47:01.114015+00:00
-- url     : https://prove2.me/theorems/22eefaa1-4526-4880-a9fa-c1b38dab6516
-- title:
--   holdScore id
-- statement:
--   Result: holdScore id. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   omit [DecidableEq ι] in
--
--   theorem holdScore_id (G : ι → ι → ℝ) (x y : ι → ℝ) : holdScore G id x y = tableForm G x y
--   ```
--
--   Module context and limits: The score uses a supplied table and precomposition of classes; side flips do not enter it. KeepsTable is an explicit hypothesis for inverse-as-adjoint and orientation results. The later author reading adopts preservation for holds but does not remove this Lean hypothesis or amend FOUNDATION_INPUTS.
--
--   Source scope parameters:
--
--   ```lean
--   universe uI uX uD uK
--   variable {ι : Type uI}
--   variable [Fintype ι] [DecidableEq ι]
--   variable {D P R Record : Type*} {ι' : Type*} [Fintype ι'] [DecidableEq ι'] [DecidableEq D]
--     [Fintype Record]
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K2_hold_score:123; pullbacks v39; source SHA-256 6ef958f4665bf38b5d47b0b531068fdc57cee8a20b837c0e17f66f223c1413c7']

import Definitions.hex_8a.hex_5a.Def_APFPaper5_K2_HoldScore
import Definitions.hex_b4.hex_01.Def_APFPaper5_K1_identity_exchange_Vocabulary
import Theorems.hex_8e.hex_a8.Thm_APFPaper5_K1_tableForm_markClass
import Theorems.hex_db.hex_1a.Thm_APFPaper5_K1_table_linearizes
import Theorems.hex_59.hex_ea.Thm_APFPaper5_K1_nondegenerate_of_faithful_identity
import Theorems.hex_d7.hex_4c.Thm_APFPaper5_K1_orientationForm_zero_of_symm
import Theorems.hex_77.hex_62.Thm_APFPaper5_K1_ledgerForm_eq_of_symm
import Theorems.hex_2f.hex_c8.Thm_APFPaper5_K1_sourcePartyScore_symm
import Theorems.hex_4f.hex_f3.Thm_APFPaper5_K1_source_counted_family_meets_all_of_K1_with_identity_exchange
import Theorems.hex_b4.hex_78.Thm_APFPaper5_K1_tableForm_symm
import Theorems.hex_86.hex_81.Thm_APFPaper5_K1_roleExchange_respects_null
import Theorems.hex_43.hex_19.Thm_APFPaper5_K1_interchangeable_posDef
import Theorems.hex_e6.hex_5d.Thm_APFPaper5_K1_tableForm_isBilinear
import Theorems.hex_bb.hex_0c.Thm_APFPaper5_K1_interchangeable_marks_satisfy_K1
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Ring
set_option autoImplicit false
universe apfNative_uI

theorem APFPaper5.K2.holdScore_id :
∀ {ι : Type apfNative_uI} [inst : Fintype.{apfNative_uI} ι] (G : ι → ι → Real) (x y : ι → Real),
  @Eq.{1} Real (@APFPaper5.K2.holdScore.{apfNative_uI} ι inst G (@id.{apfNative_uI + 1} ι) x y)
    (@APFPaper5.K1.tableForm.{apfNative_uI} ι inst G x y) := by sorry

-- Prove2me | Theorems.hex_3a.hex_ce.Thm_PositivityTheory_Xgn_TestGroupPoint_qhom_surj
-- name    : PositivityTheory.Xgn.TestGroupPoint.qhom_surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:07:30.178943+00:00
-- url     : https://prove2.me/theorems/3ace8685-bf7c-5685-bad8-cabaa579e57f
-- title:
--   Test Group Point: qhom surj
-- statement:
--   The Test Group Point construction uses the qhom surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValAtSpecMap.lean#L366-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValAtSpecMap.lean#L366-L371

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint

theorem PositivityTheory.Xgn.TestGroupPoint.qhom_surj {E : Type} [Field E] [NumberField E] (N n : ℕ) : Function.Surjective (qhom (E := E) N n) := by sorry

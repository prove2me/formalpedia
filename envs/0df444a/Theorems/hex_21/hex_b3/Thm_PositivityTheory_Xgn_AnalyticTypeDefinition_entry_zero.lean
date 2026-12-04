-- Prove2me | Theorems.hex_21.hex_b3.Thm_PositivityTheory_Xgn_AnalyticTypeDefinition_entry_zero
-- name    : PositivityTheory.Xgn.AnalyticTypeDefinition.entry_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:16:49.473505+00:00
-- url     : https://prove2.me/theorems/21b38e44-c0f9-5699-8991-f263d77e66a2
-- title:
--   Analytic Type Definition: entry zero
-- statement:
--   The Analytic Type Definition construction uses the entry zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/AnalyticTypeDefinition.lean#L98-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/AnalyticTypeDefinition.lean#L98-L112

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_01.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFrameOne
import Definitions.hex_85.hex_91.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KahlerFormsOverSubalgebraClosureProperties
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_84.hex_ae.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieMultIffExistsFrame
import Definitions.hex_d5.hex_45.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AnalyticTypeDefinition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped TensorProduct
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.AnalyticTypeDefinition

theorem PositivityTheory.Xgn.AnalyticTypeDefinition.entry_zero {E : Type} [Field E] [NumberField E] {g : ℕ} (ty : Fin g → (E →+* ℂ))
    (h : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (hh : ∀ (a : 𝓞 E) z, h (fun k => ty k (a : E) * z k) = fun k => ty k (a : E) * h z k) (j k : Fin g)
    (hjk : ty j ≠ ty k) : h (Pi.single k 1) j = 0 := by sorry

-- Prove2me | solution 1 for GlobalTheory.DepthStages.lowA_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:19:24.132529+00:00
-- url     : https://prove2.me/submissions/a7eb54d5-cb5f-4395-9312-ee30fd269827

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_5c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_2b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBlocksMulInvIntegralUnitDetStatement
import Definitions.hex_35.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootTrickFinsetCurvesBlockInverseStatement
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RebasedTypicalCurvesIsBasisStatement
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTangentOfTypeStatement
import Definitions.hex_8a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
import Theorems.hex_de.hex_70.Thm_GlobalTheory_DepthStages_exists_stageInv_zero
import Theorems.hex_33.hex_5d.Thm_GlobalTheory_DepthStages_exists_stageInv_succ
import Theorems.hex_45.hex_87.Thm_GlobalTheory_DepthStages_conclusion_of_stageInv
import Theorems.hex_26.hex_2b.Thm_GlobalTheory_T_typicalCurveEigenspace_and_basisExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.DepthStages
namespace GlobalTheory.DepthStages
theorem _root_.solution : LowAStatement := by
  intro C _ _ _ v p hp _ hv d h h0 hh ty G μ j K hj
  obtain ⟨γ₀, hγ₀⟩ := (GlobalTheory.T.typicalCurveEigenspace_and_basisExists.2 C v p hp hv d h h0 ty G μ).1
  have key : ∃ (γ : Fin d → Fin d → PowerSeries C) (dp : Fin d → ℤ), StageInv G p ty j K γ dp := by
    induction K with
    | zero => exact exists_stageInv_zero hp hv h0 hh hγ₀ hj
    | succ K ih =>
      obtain ⟨γ, dp, hI⟩ := ih
      exact exists_stageInv_succ hp hv h0 hh hI
  obtain ⟨γ, dp, hI⟩ := key
  exact ⟨γ, dp, conclusion_of_stageInv hI⟩
end GlobalTheory.DepthStages

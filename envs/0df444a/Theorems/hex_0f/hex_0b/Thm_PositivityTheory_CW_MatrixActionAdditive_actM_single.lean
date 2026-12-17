-- Prove2me | Theorems.hex_0f.hex_0b.Thm_PositivityTheory_CW_MatrixActionAdditive_actM_single
-- name    : PositivityTheory.CW.MatrixActionAdditive.actM_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:55:55.600985+00:00
-- url     : https://prove2.me/theorems/0f0be151-ee28-516e-bd19-354b5e587f43
-- title:
--   Matrix Action Additive: act M single
-- statement:
--   The Matrix Action Additive construction uses the act M single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HighestWeightKernel.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HighestWeightKernel.lean#L15-L17

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_ab.hex_54.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_HighestWeightKernel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_85.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_single
import Theorems.hex_8f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_USum_actM_single
import Theorems.hex_ec.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_actM_single
import Theorems.hex_b7.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_smE_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM IsKHWVec smD smE dS smE_apply)
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.MatrixActionAdditive
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem PositivityTheory.CW.MatrixActionAdditive.actM_single {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin n → Fin n → Module.End ℂ M) (a b : Fin n) :
    actM E (Matrix.single a b 1) = E a b := by sorry

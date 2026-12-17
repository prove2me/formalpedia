-- Prove2me | Theorems.hex_39.hex_58.Thm_P2M_PositivityTheory_CW_MatrixActionAdditive_actM_smul__a8d13dc7c022
-- name    : P2M_PositivityTheory_CW_MatrixActionAdditive_actM_smul__a8d13dc7c022
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:54:00.876069+00:00
-- url     : https://prove2.me/theorems/39589d66-9c01-5e68-9f7e-05ea4d52de50
-- title:
--   P2 M Positivity Theory CW Matrix Action Additive act M smul  a8d13dc7c022: P2 M Positivity Theory CW Matrix Action Additive act M smul  a8d13dc7c022
-- statement:
--   The P2 M Positivity Theory CW Matrix Action Additive act M smul  a8d13dc7c022 construction uses the P2 M Positivity Theory CW Matrix Action Additive act M smul  a8d13dc7c022 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HighestWeightKernel.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HighestWeightKernel.lean#L23-L25

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_ab.hex_54.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_HighestWeightKernel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b8.hex_a4.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_actM_smul__ee45d6d95b18
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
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

theorem P2M_PositivityTheory_CW_MatrixActionAdditive_actM_smul__a8d13dc7c022 {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin n → Fin n → Module.End ℂ M) (c : ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) : actM E (c • X) = c • actM E X := by sorry

alias «PositivityTheory».«CW».«MatrixActionAdditive».«actM_smul'» := P2M_PositivityTheory_CW_MatrixActionAdditive_actM_smul__a8d13dc7c022

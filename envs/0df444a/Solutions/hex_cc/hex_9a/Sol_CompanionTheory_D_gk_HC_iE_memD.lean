-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.iE_memD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:56.854099+00:00
-- url     : https://prove2.me/submissions/34af8ec8-b754-437d-a770-2f9cff9393e8

import Definitions.hex_1e.hex_4e.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LogNormEstimates
import Definitions.hex_51.hex_6d.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraThirdIndefiniteUnitary
import Definitions.hex_15.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_SopNegComm
import Definitions.hex_59.hex_fa.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LocalPointData
import Theorems.hex_58.hex_e0.Thm_CompanionTheory_D_gk_HC_adjZ_singleD
import Theorems.hex_39.hex_bd.Thm_CompanionTheory_D_gk_HC_adjZ_smulD
import Theorems.hex_f1.hex_d5.Thm_CompanionTheory_D_gk_HC_mem_upq_of_adjZD
import Theorems.hex_a2.hex_6d.Thm_CompanionTheory_D_gk_HC_sameBlock_reflD
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix WithLp
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq IsKC Eab wtSub hwSub posC KFin sameBlock)
open Formalism.MainNotions.SchurIrreducible (IsHCMod IrrU)
variable {p q : ℕ} {T : GrpData p q} {πU : URep T} {M : GKMod p q} {io : M.V →ₗ[ℂ] πU.H}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (a : Formalism.BasicNotions.TH.Ix p q) : Complex.I • Eab a a ∈ upq p q :=
  mem_upq_of_adjZD (by
    rw [adjZ_smulD, adjZ_singleD a a (sameBlock_reflD a), show star Complex.I = -Complex.I from Complex.conj_I, neg_smul])
end CompanionTheory.D.gk.HC

-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.hW_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:21:54.403253+00:00
-- url     : https://prove2.me/submissions/8498d3bf-37a8-4b1f-b0d2-87dbfc939ced

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_33.hex_62.Thm_Formalism_L2_Th1_E_TransW_Sim_mul
import Theorems.hex_d2.hex_8f.Thm_Formalism_L2_Th1_E_TransW_Sim_mul_left
import Theorems.hex_f0.hex_db.Thm_Formalism_L2_Th1_E_TransW_Sim_sq
import Theorems.hex_25.hex_38.Thm_Formalism_L2_Th1_E_TransW_hW_sim
import Theorems.hex_9b.hex_86.Thm_Formalism_L2_Th1_E_TransW_eW_sim
import Theorems.hex_10.hex_f2.Thm_Formalism_L2_Th1_E_TransW_eW_prod
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open Formalism.L2.Th1.E.TransW
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
open Classical
namespace Formalism.L2.Th1.E.TransW
theorem _root_.solution (hS : AnalyticSysW) (hA : PtWAdd) (hU : Unif l L ι W) (t₀ : ℂ) (M : ℕ) (hM : 0 < M)
    (h0 : (M : ℂ) * t₀ ∈ L.lattice) (h0' : t₀ ∉ L.lattice) (a b p q : ℂ)
    (ha : (M : ℂ) * a ∈ L.lattice) (hb : (M : ℂ) * b ∈ L.lattice) (hp : (M : ℂ) * p ∈ L.lattice)
    (hq : (M : ℂ) * q ∈ L.lattice) (hab : a - (p + q) ∈ L.lattice) (hbb : b - (p - q) ∈ L.lattice)
    (hq' : ptW l L ι W q ≠ 0) (hp' : p + t₀ ∉ L.lattice) :
    Sim (hW l L ι W t₀ a * hW l L ι W t₀ b)
      (C (ι (opU L q (sgStar L) 0) ^ 2) * (C (px W (ptW l L ι W q)) - xT W (ptW l L ι W (p + t₀))) *
        hW l L ι W t₀ p ^ 2) := by
  have h1 : Sim (hW l L ι W t₀ a) (C (ι (opU L t₀ (sgStar L) 0))⁻¹ * eW l L ι W (p + t₀ + q)) := by
    refine (hW_sim l L ι W t₀ a M hM ha h0 h0').trans (Sim.mul_left _ ?_)
    refine eW_sim l L ι W _ _ M hM ?_ ?_
    · rw [mul_add, mul_add]
      exact add_mem (add_mem hp h0) hq
    · have e : a + t₀ - (p + t₀ + q) = a - (p + q) := by ring
      rw [e]
      exact hab
  have h2 : Sim (hW l L ι W t₀ b) (C (ι (opU L t₀ (sgStar L) 0))⁻¹ * eW l L ι W (p + t₀ - q)) := by
    refine (hW_sim l L ι W t₀ b M hM hb h0 h0').trans (Sim.mul_left _ ?_)
    refine eW_sim l L ι W _ _ M hM ?_ ?_
    · rw [mul_sub, mul_add]
      exact sub_mem (add_mem hp h0) hq
    · have e : b + t₀ - (p + t₀ - q) = b - (p - q) := by ring
      rw [e]
      exact hbb
  have h3 := hW_sim l L ι W t₀ p M hM hp h0 h0'
  have h4 := h1.mul h2
  have e : C (ι (opU L t₀ (sgStar L) 0))⁻¹ * eW l L ι W (p + t₀ + q) *
      (C (ι (opU L t₀ (sgStar L) 0))⁻¹ * eW l L ι W (p + t₀ - q)) =
      C (ι (opU L q (sgStar L) 0) ^ 2) * (C (px W (ptW l L ι W q)) - xT W (ptW l L ι W (p + t₀))) *
        (C (ι (opU L t₀ (sgStar L) 0))⁻¹ * eW l L ι W (p + t₀)) ^ 2 := by
    rw [mul_mul_mul_comm, eW_prod hS hA hU (p + t₀) q hp' hq']
    ring
  rw [e] at h4
  exact h4.trans (Sim.mul_left _ h3.sq.symm)
end Formalism.L2.Th1.E.TransW

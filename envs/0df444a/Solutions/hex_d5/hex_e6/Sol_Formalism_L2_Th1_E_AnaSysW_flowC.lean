-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.flowC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:19:25.99897+00:00
-- url     : https://prove2.me/submissions/37102f09-283b-445f-b17c-f0bb65d726b8

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_c3.hex_db.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_add
import Theorems.hex_8f.hex_43.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_const
import Theorems.hex_af.hex_c2.Thm_Formalism_L2_Th1_E_AnaSysW_T_xf
import Theorems.hex_13.hex_9e.Thm_Formalism_L2_Th1_E_AnaSysW_T_yf
import Theorems.hex_80.hex_2a.Thm_Formalism_L2_Th1_E_AnaSysW_hasDeriv_xf
import Theorems.hex_8a.hex_11.Thm_Formalism_L2_Th1_E_AnaSysW_hasDeriv_yf
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_c8.hex_6a.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_pow
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_2c.hex_7d.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_const
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_7e.hex_89.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_pow
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_5e.hex_0b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_const
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_2c.hex_c5.Thm_Formalism_L2_Th1_E_AnaSys_ev_notMem
import Theorems.hex_bf.hex_ae.Thm_Formalism_L2_Th1_F_EndoZ_ev_notMem
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_2a.hex_97.Thm_Formalism_L2_Th1_F_TaylorWp_T_const
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_28.hex_cc.Thm_Formalism_L2_Th1_F_TaylorWp_T_pow
import Theorems.hex_06.hex_cc.Thm_Formalism_L2_Th1_F_Taylor_taylor0_congr
import Theorems.hex_be.hex_16.Thm_Formalism_L2_Th1_F_Taylor_taylor0_deriv
import Theorems.hex_27.hex_79.Thm_Formalism_L2_Th1_F_taylorRing
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_56.hex_2d.Thm_Formalism_LT_CoeffP_Bd_pow
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b8.hex_3d.Thm_Formalism_LT_LTL_Cong_pow
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_11.hex_66.Thm_Formalism_LT_LTL_Near_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
open F.TaylorWp
variable (L : PeriodPair) (V : WeierstrassCurve ℂ) (t : ℂ)
variable {L V}
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (h2 : A.g₂ V = L.g₂) (h3 : A.g₃ V = L.g₃) (ht : t ∉ L.lattice) :
    A.IsFlow (A.curveS V) (derivative ℂ) (F.taylor0 (xf L V t)) (F.taylor0 (yf L V t)) := by
  have hr := F.taylorRing
  have hx := T_xf L V t ht
  have hy := T_yf L V t ht
  refine ⟨?_, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    have hl := (T.add hr (T.add hr (T.pow hr hy 2) (T.mul hr (T.mul hr (T.const hr V.a₁) hx) hy))
      (T.mul hr (T.const hr V.a₃) hy)).2
    have hq := (T.add hr (T.add hr (T.add hr (T.pow hr hx 3) (T.mul hr (T.const hr V.a₂) (T.pow hr hx 2)))
      (T.mul hr (T.const hr V.a₄) hx)) (T.const hr V.a₆)).2
    refine hl.symm.trans (Eq.trans ?_ hq)
    apply F.Taylor.taylor0_congr
    filter_upwards [AnaSys.ev_notMem L t ht] with z hz
    have h := L.derivWeierstrassP_sq (z + t) hz
    rw [← h2, ← h3] at h
    simp only [xf, yf, A.g₂, A.g₃, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h ⊢
    linear_combination h / 4
  · have hq := (T.add hr (T.add hr (T.mul hr (T.const hr 2) hy) (T.mul hr (T.const hr V.a₁) hx))
      (T.const hr V.a₃)).2
    have c2 : (C (2 : ℂ) : PowerSeries ℂ) = 2 := map_ofNat C 2
    rw [c2] at hq
    rw [← F.Taylor.taylor0_deriv]
    refine Eq.trans ?_ hq
    apply F.Taylor.taylor0_congr
    filter_upwards [AnaSys.ev_notMem L t ht] with z hz
    rw [(hasDeriv_xf L V t z hz).deriv]
    simp only [yf]
    ring
  · have hq := (T.add hr (T.add hr (T.add hr (T.mul hr (T.const hr 3) (T.pow hr hx 2))
      (T.mul hr (T.mul hr (T.const hr 2) (T.const hr V.a₂)) hx)) (T.const hr V.a₄))
      (T.mul hr (T.const hr (-V.a₁)) hy)).2
    have c2 : (C (2 : ℂ) : PowerSeries ℂ) = 2 := map_ofNat C 2
    have c3 : (C (3 : ℂ) : PowerSeries ℂ) = 3 := map_ofNat C 3
    rw [c2, c3, map_neg, neg_mul, ← sub_eq_add_neg] at hq
    rw [← F.Taylor.taylor0_deriv]
    refine Eq.trans ?_ hq
    apply F.Taylor.taylor0_congr
    filter_upwards [AnaSys.ev_notMem L t ht] with z hz
    rw [(hasDeriv_yf L V t z hz).deriv, ← h2]
    simp only [xf, yf, A.g₂, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
end Formalism.L2.Th1.E.AnaSysW

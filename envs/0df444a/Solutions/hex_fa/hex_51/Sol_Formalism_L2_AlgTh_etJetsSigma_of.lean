-- Prove2me | solution 1 for Formalism.L2.AlgTh.etJetsSigma_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:06:10.863487+00:00
-- url     : https://prove2.me/submissions/c1a94d40-a0a8-449f-aa2c-ee7234067c68

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_92.hex_b9.Thm_Formalism_L2_AlgTh_TorsionPointJets_mem_ball
import Theorems.hex_79.hex_3d.Thm_Formalism_L2_AlgTh_TorsionPointJets_core_zero
import Theorems.hex_6d.hex_b2.Thm_Formalism_L2_AlgTh_TorsionPointJets_core_pow
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a9.hex_03.Thm_Formalism_ELL_VeluIntegrality_mem_ball
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_59.hex_db.Thm_Formalism_L2_Th1_E_AnaSysW_wpBridge
import Theorems.hex_3e.hex_cf.Thm_Formalism_L2_Th1_E_AnaSys_cc_phL
import Theorems.hex_20.hex_a6.Thm_Formalism_L2_Th1_E_AnaSys_gT_mem
import Theorems.hex_da.hex_14.Thm_Formalism_L2_Th1_E_AnaSys_wpBridge
import Theorems.hex_8e.hex_9a.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_mem_ball
import Theorems.hex_3c.hex_9c.Thm_Formalism_L2_Th1_E_Shape_mem_ball
import Theorems.hex_e3.hex_fe.Thm_Formalism_L2_Th1_E_Tor_cc_phL
import Theorems.hex_a1.hex_dc.Thm_Formalism_L2_Th1_E_wpBridge
import Theorems.hex_3d.hex_da.Thm_Formalism_L2_Th1_Top_CAux_frame
import Theorems.hex_fe.hex_55.Thm_Formalism_L2_Th1_Top_jetsCM
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open TorsionPointJets
namespace Formalism.L2.AlgTh
theorem _root_.solution (h1 : EtPower) (h2 : LogDerJets) (h3 : PowLogDer) : EtJetsSigma := by
  intro dK L hsq hmod hcm p _ ι hp2 hpd hW α t M hαq hα hαt hM hMt i
  obtain ⟨hlp, hu, -⟩ := Formalism.L2.Th1.Top.CAux.frame L ι hW
  have hph0 := Formalism.L2.Th1.E.AnaSys.cc_phL p L ι
  have hphC : Formalism.L2.Th1.Top.phC p L ι = Formalism.L2.Th1.E.phL p L ι := by
    unfold Formalism.L2.Th1.Top.phC Formalism.L2.Th1.E.phL
    rw [Formalism.L2.Th1.E.wpBridge p L ι]
  have hj : ∀ k, 1 ≤ k → Formalism.L2.Th1.C.jet (Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.E.curveL p L ι))
      (Formalism.L2.Th1.E.phL p L ι) k ∈ Formalism.G.unitBall ℂ_[p] := by
    intro k hk
    rw [mem_ball, ← hphC]
    exact Formalism.L2.Th1.Top.jetsCM dK L hmod hcm p hp2 hpd ι hW k hk
  have hG : Formalism.L2.Th1.E.gT p L ι t = Formalism.L2.Th1.B.fExp (Formalism.L2.Th1.E.phL p L ι) *
      PowerSeries.subst (Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.E.curveL p L ι))
        (PowerSeries.map (ι : ℂ →+* ℂ_[p])
          (Formalism.L2.Th1.F.taylor0 (Formalism.L2.Th1.F.opU L t (Formalism.L2.Th1.F.sgStar L)))) := rfl
  have hjet : ∀ j : ℕ, ι (iteratedDeriv j (Formalism.L2.Th1.F.opU L t (Formalism.L2.Th1.F.sgStar L)) 0) =
      ((j.factorial : ℕ) : ℂ_[p]) * PowerSeries.coeff j (PowerSeries.map (ι : ℂ →+* ℂ_[p])
          (Formalism.L2.Th1.F.taylor0 (Formalism.L2.Th1.F.opU L t (Formalism.L2.Th1.F.sgStar L)))) := by
    intro j
    rw [PowerSeries.coeff_map, Formalism.L2.Th1.F.taylor0, PowerSeries.coeff_mk]
    simp only [RingEquiv.coe_toRingHom, map_div₀, map_natCast]
    rw [mul_div_assoc', mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))]
  have hMpos : 0 < ‖(M : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hM.ne')
  have hM1 : ‖(M : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ M
  rw [hjet i]
  by_cases ht : t ∈ L.lattice
  · obtain ⟨ε, hε, hGe⟩ := Formalism.L2.Th1.E.AnaSys.gT_mem p L ι t ht
    have hb := core_zero hlp hu hph0 hj hG ε hε.le hGe i
    calc _ ≤ 1 * 1 := mul_le_mul hb (pow_le_one₀ (norm_nonneg _) hM1) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  · obtain ⟨hc, V, ⟨hV0, hVi⟩, hpow⟩ := h1 dK L hsq hmod hcm p ι hp2 hpd hW α t M hαq hα hαt ht hM hMt
    have hc0 : ι (Formalism.L2.Th1.F.opU L t (Formalism.L2.Th1.F.sgStar L) 0) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hc
      exact zero_ne_one hc
    have hF0 : ‖PowerSeries.constantCoeff (PowerSeries.map (ι : ℂ →+* ℂ_[p])
        (Formalism.L2.Th1.F.taylor0 (Formalism.L2.Th1.F.opU L t (Formalism.L2.Th1.F.sgStar L))))‖ ≤ 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← one_mul (PowerSeries.coeff 0 _)]
      have e0 := hjet 0
      rw [Nat.factorial_zero, Nat.cast_one] at e0
      rw [← e0, iteratedDeriv_zero, hc]
    have hb := core_pow h2 h3 hlp hu hph0 hj hG hF0 _ hc0 M hM hV0 (fun n => (mem_ball _).2 (hVi n)) hpow i
    calc _ ≤ ‖(M : ℂ_[p])‖⁻¹ ^ i * ‖(M : ℂ_[p])‖ ^ i := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hMpos.ne', one_pow]
end Formalism.L2.AlgTh

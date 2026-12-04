-- Prove2me | solution 1 for Formalism.L2.AlgTh.etJetsTh0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:45:51.197213+00:00
-- url     : https://prove2.me/submissions/92f79dad-4da2-47ff-be2c-169a605b4ba6

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_66.hex_69.Thm_Formalism_L2_Th1_B_KFin_norm_two
import Theorems.hex_2c.hex_dd.Thm_Formalism_L2_Th1_B_KKer_norm_two
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_96.hex_91.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two
import Theorems.hex_c3.hex_6f.Thm_Formalism_L2_Th1_E_analyticTrans
import Theorems.hex_08.hex_37.Thm_Formalism_L2_Th1_E_opUTh0Root
import Theorems.hex_d6.hex_23.Thm_Formalism_L2_Th1_Top_CAux_norm_two
import Theorems.hex_d1.hex_c2.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_two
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
theorem _root_.solution (h : EtJetsSigma) : EtJetsTh0 := by
  intro dK L hsq hmod hcm p _ ι hp2 hpd hW ω₀ hω hω2 α t M hαq hα hαt hM hMt i
  have h2n : ‖(2 : ℂ_[p])‖ = 1 := Formalism.L2.Th1.Top.CAux.norm_two hp2
  have hp2' : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 hd)
  have hMω : (M : ℂ) * ω₀ ∈ L.lattice := by
    have := L.lattice.nsmul_mem hω M
    rwa [nsmul_eq_mul] at this
  have hαω : α * ω₀ ∈ L.lattice := by
    obtain ⟨m, n, rfl⟩ := hαq
    have h1 := zsmul_mem hω m
    have h2 := zsmul_mem (hcm ω₀ hω) n
    have h3 := L.lattice.add_mem h1 h2
    simp only [zsmul_eq_mul] at h3
    convert h3 using 1
    ring
  have h2t : ((2 * M : ℕ) : ℂ) * t ∈ L.lattice := by
    have := L.lattice.add_mem hMt hMt
    convert this using 1
    push_cast
    ring
  have h2t0 : ((2 * M : ℕ) : ℂ) * (ω₀ / 2) ∈ L.lattice := by
    convert hMω using 1
    push_cast
    ring
  obtain ⟨ζ, m, hm, hζ, hop⟩ := Formalism.L2.Th1.E.opUTh0Root L t (ω₀ / 2) (2 * M) (by omega) h2t h2t0 hω2
  have hc : ‖ι (Formalism.L2.Th1.F.opU L (ω₀ / 2) (Formalism.L2.Th1.F.sgStar L) 0)‖ = 1 := by
    refine (Formalism.L2.Th1.E.analyticTrans p L ι hW (ω₀ / 2) 2 two_pos hp2' ?_ hω2).1
    convert hω using 1
    push_cast
    ring
  have hζn : ‖ι ζ‖ = 1 := by
    have e : (ι ζ) ^ m = 1 := by rw [← map_pow, hζ, map_one]
    have e2 : ‖ι ζ‖ ^ m = 1 := by rw [← norm_pow, e, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 e2
  have hq2 : IsQInt dK (2 * α) := by
    obtain ⟨m', n', rfl⟩ := hαq
    exact ⟨2 * m', 2 * n', by push_cast; ring⟩
  have hα2 : ‖ι (2 * α)‖ = 1 := by
    rw [map_mul, map_ofNat, norm_mul, h2n, hα, one_mul]
  have hαt2 : 2 * α * (t + ω₀ / 2) ∈ L.lattice := by
    have := L.lattice.add_mem (L.lattice.add_mem hαt hαt) hαω
    convert this using 1
    ring
  have hMt2 : ((2 * M : ℕ) : ℂ) * (t + ω₀ / 2) ∈ L.lattice := by
    have := L.lattice.add_mem (L.lattice.add_mem hMt hMt) hMω
    convert this using 1
    push_cast
    ring
  have hb := h dK L hsq hmod hcm p ι hp2 hpd hW (2 * α) (t + ω₀ / 2) (2 * M) hq2 hα2 hαt2 (by omega) hMt2 i
  have hnM : ‖((2 * M : ℕ) : ℂ_[p])‖ = ‖(M : ℂ_[p])‖ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, norm_mul, h2n, one_mul]
  rw [hnM] at hb
  rw [hop, iteratedDeriv_const_mul_field, map_mul, norm_mul, map_mul, norm_mul, map_inv₀, norm_inv, hc, hζn,
    inv_one, one_mul, one_mul]
  exact hb
end Formalism.L2.AlgTh

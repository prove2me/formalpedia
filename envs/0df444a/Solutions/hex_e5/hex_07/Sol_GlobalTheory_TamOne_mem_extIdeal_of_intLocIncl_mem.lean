-- Prove2me | solution 1 for GlobalTheory.TamOne.mem_extIdeal_of_intLocIncl_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:48.424244+00:00
-- url     : https://prove2.me/submissions/b55efabf-3c94-483a-9921-d834e87222b1

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_d2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntegersQuotientSurjection
import Theorems.hex_87.hex_ef.Thm_GlobalTheory_TamOne_tmul_algebraMap_mul_eq
import Theorems.hex_26.hex_fd.Thm_GlobalTheory_TamOne_coe_algebraMap_ringOfIntegers
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3a.hex_a2.Thm_GlobalTheory_AdelicU_SelfDual_exists_dualFamily_integers
import Theorems.hex_53.hex_3c.Thm_GlobalTheory_AdelicU_SelfDual_valuation_le_one_of_intLoc
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_36.hex_21.Thm_GlobalTheory_TamOne_coe_intLocIncl
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open scoped WithZero
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.TamOne
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (x : 𝓞 E)
    (hx : intLocIncl v x ∈ (extIdeal v).map (intLocIncl v)) : x ∈ extIdeal v := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hπv : v.valuation (maximalRealSubfield E)
      (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) π) = WithZero.exp (-1) :=
    (v.valuation_of_algebraMap (K := maximalRealSubfield E) π).trans hπ
  let S : Ideal (intLoc (maximalRealSubfield E) E v) :=
    { carrier := {z | (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) π)⁻¹ •
          (z : Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E) ∈ intLoc (maximalRealSubfield E) E v}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, AddMemClass.coe_add, smul_add] at ha hb ⊢
        exact add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c z hz => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, MulMemClass.coe_mul] at hz ⊢
        rw [← mul_smul_comm]
        exact mul_mem c.2 hz }
  have hval : ∀ c : maximalRealSubfield E, Valued.v (algebraMap (maximalRealSubfield E) (Fv (maximalRealSubfield E) v) c) =
      v.valuation (maximalRealSubfield E) c := fun c => HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v c
  have hIS : (extIdeal v).map (intLocIncl v) ≤ S := by
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro t ht
    change (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) π)⁻¹ •
      ((intLocIncl v (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) t) : intLoc (maximalRealSubfield E) E v) :
        Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E) ∈ intLoc (maximalRealSubfield E) E v
    rw [coe_intLocIncl, coe_algebraMap_ringOfIntegers, ← mul_one (algebraMap (maximalRealSubfield E) E _),
      tmul_algebraMap_mul_eq, TensorProduct.smul_tmul']
    have h1 : v.valuation (maximalRealSubfield E) (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) t) ≤
        WithZero.exp (-1) := by
      refine (v.valuation_of_algebraMap (K := maximalRealSubfield E) t).trans_le ?_
      have := (v.intValuation_le_pow_iff_mem t 1).2 (by rwa [pow_one])
      simpa using this
    have hmem : (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) π)⁻¹ •
        (algebraMap (maximalRealSubfield E) (Fv (maximalRealSubfield E) v)
          (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) t) * 1) ∈
        v.adicCompletionIntegers (maximalRealSubfield E) := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, Algebra.smul_def, mul_one, ← map_mul,
        hval, map_mul, map_inv₀, hπv]
      calc (WithZero.exp (-1))⁻¹ * v.valuation (maximalRealSubfield E)
              (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) t)
          ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) := by gcongr
        _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
    exact tmul_mem_intLoc (E := E) hmem (1 : 𝓞 E)
  have hxS := hIS hx
  change (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) π)⁻¹ •
    ((intLocIncl v x : intLoc (maximalRealSubfield E) E v) :
      Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E) ∈ intLoc (maximalRealSubfield E) E v at hxS
  rw [coe_intLocIncl, ← TensorProduct.tmul_smul] at hxS
  obtain ⟨k, s, φ, hφ, hsum⟩ :=
    GlobalTheory.AdelicU.SelfDual.exists_dualFamily_integers (F := maximalRealSubfield E) (E := E)
  have hr : ∀ j, ∃ r : 𝓞 (maximalRealSubfield E), r ∈ v.asIdeal ∧
      φ j (x : E) = algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) r := by
    intro j
    obtain ⟨r, hr⟩ := hφ x j
    refine ⟨r, ?_, hr.symm⟩
    have h1 := GlobalTheory.AdelicU.SelfDual.valuation_le_one_of_intLoc (v := v) (φ j) (hφ · j)
      (e := (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) π)⁻¹ • (x : E)) hxS
    rw [map_smul, smul_eq_mul, map_mul, map_inv₀, hπv, ← hr] at h1
    rw [← v.valuation_lt_one_iff_mem (K := maximalRealSubfield E)]
    have h2 : v.valuation (maximalRealSubfield E) (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) r) ≤
        WithZero.exp (-1) := by
      calc _ = WithZero.exp (-1) * ((WithZero.exp (-1))⁻¹ *
              v.valuation (maximalRealSubfield E) (algebraMap (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) r)) := by
            rw [← mul_assoc, mul_inv_cancel₀ WithZero.exp_ne_zero, one_mul]
        _ ≤ WithZero.exp (-1) * 1 := by gcongr
        _ = _ := mul_one _
    exact h2.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  choose r hrv hr using hr
  have hx' : x = ∑ j, algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) (r j) * s j := by
    apply RingOfIntegers.ext
    conv_lhs => rw [← hsum (x : E)]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr j, Algebra.smul_def]
    congr 1
  rw [hx']
  exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hrv j))
end GlobalTheory.TamOne

-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.exists_inv_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:08:17.619608+00:00
-- url     : https://prove2.me/submissions/350fbcf1-b9ff-4eb6-9659-02ab5bd608ac

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_4b.hex_f6.Thm_GlobalTheory_NormSum_VacInt_pr_dvd_iff
import Theorems.hex_bd.hex_c8.Thm_GlobalTheory_NormSum_VacInt_mkInt_mem
import Theorems.hex_75.hex_f3.Thm_GlobalTheory_NormSum_VacInt_one_tmul_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_30.Thm_Formalism_UG_P_levelaf_decomp
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f8.hex_02.Thm_GlobalTheory_UnRep_Nakayama_mem_jacobson
import Theorems.hex_df.hex_79.Thm_GlobalTheory_UnRep_Nakayama_valuation_natCast_lt_one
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
local notation "𝔸" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {E : Type} [Field E] [NumberField E]
local notation "𝒜" => E ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ
local notation "𝒮" => tensInt (F := ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ) (intOE E) (intAd ℚ)
namespace GlobalTheory.NormSum.VacInt
theorem _root_.solution {s : 𝒜} (hs : s ∈ 𝒮) : ∃ t ∈ 𝒮, (1 + (1 : E) ⊗ₜ[ℚ] unif * s) * t = 1 := by
  let φ : intAd ℚ →+* 𝒮 := ((Algebra.TensorProduct.includeRight : 𝔸 →ₐ[ℚ] 𝒜).toRingHom.comp
    (intAd ℚ).subtype).codRestrict _ fun y => one_tmul_mem y.2
  let ψ : 𝓞 E →+* 𝒮 := ((inclE (F := ℚ) 𝔸).comp (algebraMap (𝓞 E) E)).codRestrict _ fun y => adelstab_incl_int y
  have hint : φ.IsIntegral := by
    letI := φ.toAlgebra
    rintro ⟨x, hx⟩
    obtain ⟨r, hr, rfl⟩ := levelaf_decomp (fun j => Module.finBasis ℤ (𝓞 E) j) (Module.Basis.span_eq _) hx
    have e : (⟨_, hx⟩ : 𝒮) = ∑ j, (φ ⟨r j, hr j⟩ * ψ (Module.finBasis ℤ (𝓞 E) j) : 𝒮) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      dsimp only
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = ((1 : E) ⊗ₜ[ℚ] r j) * (algebraMap (𝓞 E) E (Module.finBasis ℤ (𝓞 E) j) ⊗ₜ[ℚ] (1 : 𝔸))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    show IsIntegral (intAd ℚ) (⟨_, hx⟩ : 𝒮)
    rw [e]
    refine IsIntegral.sum _ fun j _ => IsIntegral.mul isIntegral_algebraMap ?_
    exact (map_isIntegral_int ψ (RingOfIntegers.isIntegral _)).tower_top
  have hj : (⟨unif, mkInt_mem _ _⟩ : intAd ℚ) ∈ Ideal.jacobson (⊥ : Ideal (intAd ℚ)) :=
    GlobalTheory.UnRep.Nakayama.mem_jacobson ℚ ⟨unif, mkInt_mem _ _⟩ fun v =>
      GlobalTheory.UnRep.Nakayama.valuation_natCast_lt_one ℚ _ v ((pr_dvd_iff v _).1 dvd_rfl)
  have hj' : φ ⟨unif, mkInt_mem _ _⟩ ∈ Ideal.jacobson (⊥ : Ideal 𝒮) := by
    rw [Ideal.jacobson, Ideal.mem_sInf] at hj ⊢
    rintro M ⟨-, hM⟩
    exact hj (I := M.comap φ) ⟨bot_le, Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' φ hint M⟩
  obtain ⟨t, ht⟩ := (Ideal.mem_jacobson_bot.1 hj' ⟨s, hs⟩).exists_right_inv
  refine ⟨t, t.2, ?_⟩
  rw [add_comm]
  exact congrArg Subtype.val ht
end GlobalTheory.NormSum.VacInt

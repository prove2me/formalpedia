-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.hilbert90_integral_ideles_of_moved_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:35:03.586132+00:00
-- url     : https://prove2.me/submissions/5a1d5497-c158-4ae2-b5fa-80822667362c

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_bd.hex_c8.Thm_GlobalTheory_NormSum_VacInt_mkInt_mem
import Theorems.hex_75.hex_f3.Thm_GlobalTheory_NormSum_VacInt_one_tmul_mem
import Theorems.hex_f1.hex_4e.Thm_GlobalTheory_NormSum_VacInt_exists_inv_one_add
import Theorems.hex_66.hex_40.Thm_GlobalTheory_NormSum_VacInt_eps_mem
import Theorems.hex_62.hex_75.Thm_GlobalTheory_NormSum_VacInt_exists_half_adele
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2d.hex_d5.Thm_Formalism_UG_P_csDual_sig_mem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
theorem _root_.solution (c : E ≃ₐ[ℚ] E) (hcc : c * c = 1) (P : ℕ → Prop)
    (h : ∀ q : ℕ, q.Prime → P q → ∀ I : Ideal (𝓞 E), I.IsPrime → (q : 𝓞 E) ∈ I → c • I ≠ I)
    {u : 𝒜} (hu : u ∈ 𝒮) (hn : u * sigR (c : E →ₐ[ℚ] E) 𝔸 u = 1) (hs : eps E P * (u - 1) = u - 1) :
    ∃ x : (𝒜)ˣ, (x : 𝒜) ∈ 𝒮 ∧ ((x⁻¹ : (𝒜)ˣ) : 𝒜) ∈ 𝒮 ∧ (x : 𝒜) = u * sigR (c : E →ₐ[ℚ] E) 𝔸 x ∧
      ∃ y ∈ 𝒮, (x : 𝒜) - 1 = eps E P * y := by
  obtain ⟨a, ha, r, hr, s, hs', h0, h1, h2⟩ := exists_half_adele c hcc P h
  have hσσ : ∀ z : 𝒜, sigR (c : E →ₐ[ℚ] E) 𝔸 (sigR (c : E →ₐ[ℚ] E) 𝔸 z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have : c (c x) = x := DFunLike.congr_fun hcc x
      simp [sigR, this]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hε := sig_eps (c : E →ₐ[ℚ] E) P
  have hεε := eps_idem (E := E) P
  have hεm := eps_mem (E := E) P
  have h0' := congrArg (sigR (c : E →ₐ[ℚ] E) 𝔸) h0
  rw [map_mul, hε] at h0'
  have hπ : (1 : E) ⊗ₜ[ℚ] unif ∈ 𝒮 := one_tmul_mem (mkInt_mem _ _)
  have ha' := csDual_sig_mem (c : E →ₐ[ℚ] E) ha
  have hu' := csDual_sig_mem (c : E →ₐ[ℚ] E) hu
  set σ := sigR (c : E →ₐ[ℚ] E) 𝔸
  set ε := eps E P
  set π := (1 : E) ⊗ₜ[ℚ] unif
  obtain ⟨t, ht, e⟩ := exists_inv_one_add (s := 2 * ε * s + π * s * s + (u + σ u - 2) * r)
    (add_mem (add_mem (mul_mem (mul_mem (ofNat_mem _ 2) hεm) hs') (mul_mem (mul_mem hπ hs') hs'))
      (mul_mem (sub_mem (add_mem hu hu') (ofNat_mem _ 2)) hr))
  have hxy : (a + u * σ a + (1 - ε)) * ((a + σ u * σ a + (1 - ε)) * t) = 1 := by
    refine Eq.trans ?_ e
    rw [← mul_assoc]
    refine congrArg (· * t) (show _ = 1 + π * _ from ?_)
    linear_combination (σ a * σ a) * hn + (u + σ u - 2) * h1 + (a + σ a + ε + π * s) * h2 - 2 * h0 - (u + σ u) * h0'
      + 2 * hεε
  refine ⟨Units.mkOfMulEqOne _ _ hxy, add_mem (add_mem ha (mul_mem hu ha')) (sub_mem (one_mem _) hεm),
    mul_mem (add_mem (add_mem ha (mul_mem hu' ha')) (sub_mem (one_mem _) hεm)) ht, ?_,
    a + u * σ a - 1, sub_mem (add_mem ha (mul_mem hu ha')) (one_mem _), ?_⟩
  · rw [Units.val_mkOfMulEqOne, map_add, map_add, map_mul, map_sub, map_one, hσσ, hε]
    linear_combination (-a) * hn + hs
  · rw [Units.val_mkOfMulEqOne]
    linear_combination - h0 - u * h0'
end GlobalTheory.NormSum.VacInt

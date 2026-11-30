-- Prove2me | solution 1 for PI.SRW.measure_isomorphism_at_infinity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:54:38.10052+00:00
-- url     : https://prove2.me/submissions/1789685c-adfa-4ad9-9718-1907c863af21

import Mathlib
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fc.hex_31.Thm_PI_SRW_first_dual_reduction
import Theorems.hex_21.hex_3e.Thm_PI_SRW_second_dual_reduction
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW
namespace PI.SRW
theorem _root_.solution : IsoStep := by
  intro E _ _ _ S r T aa F0 Λ hC f hF
  have hE := first_dual_reduction E S r T aa F0 Λ hC
  have hFd := second_dual_reduction E S r T aa F0 Λ hC f hF
  obtain ⟨_, _, _, _, _, hne, _, ⟨x, hx⟩⟩ := hC
  obtain ⟨x', hx'⟩ : ∃ x' : 𝓞 E, (x' : E) = star (x : E) :=
    ⟨RingOfIntegers.mapRingHom (starRingEnd E) x, rfl⟩
  have herm : ∀ u v, star (S.hT u v) = S.hT v u := fun u v => by
    rw [← starRingEnd_apply]
    exact LinearMap.isSymm_def.1 S.herm u v
  have hfe : ∀ c a, S.hT (f c) (F0.e a) = if a = c then 1 else 0 := fun c a => by
    rw [← herm, hF.1 a c]
    by_cases h : a = c <;> simp [h]
  have addm : ∀ {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} {u v : E}, u ∈ I → v ∈ I → u + v ∈ I :=
    fun hu hv => FractionalIdeal.mem_coe.1
      (Submodule.add_mem _ (FractionalIdeal.mem_coe.2 hu) (FractionalIdeal.mem_coe.2 hv))
  have negm : ∀ {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} {u : E}, u ∈ I → -u ∈ I :=
    fun hu => FractionalIdeal.mem_coe.1 (Submodule.neg_mem _ (FractionalIdeal.mem_coe.2 hu))
  have zerom : ∀ {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E}, (0 : E) ∈ I :=
    FractionalIdeal.mem_coe.1 (Submodule.zero_mem _)
  have summ : ∀ {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} (g : Fin r → E), (∀ k, g k ∈ I) →
      ∑ k, g k ∈ I :=
    fun g hg => FractionalIdeal.mem_coe.1 (Submodule.sum_mem _ (fun k _ => FractionalIdeal.mem_coe.2 (hg k)))
  have intm : ∀ {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} (o : 𝓞 E) {t : E}, t ∈ I → (o : E) * t ∈ I := by
    intro I o t ht
    have h1 := Submodule.smul_mem (I : Submodule (𝓞 E) E) o (FractionalIdeal.mem_coe.2 ht)
    rw [Algebra.smul_def] at h1
    exact FractionalIdeal.mem_coe.1 h1
  have hff : ∀ k b, S.hT (f k) (f b) ∈ aa k * aa b := by
    intro k b
    have hle : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) (S.hT (f k) (f b)) * (aa b)⁻¹ ≤ aa k := by
      rw [FractionalIdeal.mul_le]
      intro i hi j hj
      obtain ⟨z, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hi
      have h1 : S.hT (f k) (j • f b) ∈ aa k := hF.2.2 k _ (hFd b j hj)
      rw [map_smul, smul_eq_mul] at h1
      rw [smul_mul_assoc, mul_comm (S.hT (f k) (f b)) j]
      exact FractionalIdeal.mem_coe.1 (Submodule.smul_mem _ z (FractionalIdeal.mem_coe.2 h1))
    have h2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) (S.hT (f k) (f b)) * (aa b)⁻¹ * aa b ≤
        aa k * aa b := by gcongr
    rw [mul_assoc, inv_mul_cancel₀ (hne b), mul_one] at h2
    exact h2 (FractionalIdeal.mem_spanSingleton_self _ _)
  have hprod : ∀ k b (t s : E), t ∈ aa k * aa b → s ∈ (aa k)⁻¹ → t * s ∈ aa b := by
    intro k b t s ht hs
    have h1 := FractionalIdeal.mul_mem_mul ht hs
    rwa [mul_comm (aa k) (aa b), mul_assoc, mul_inv_cancel₀ (hne k), mul_one] at h1
  let c : Fin r → Fin r → E := fun a b =>
    if a < b then -S.hT (f a) (f b) else if a = b then -(S.hT (f b) (f b) * (x : E)) else 0
  let f' : Fin r → S.V := fun b => f b + ∑ k, c k b • F0.e k
  have hc_mem : ∀ k b, star (c k b) ∈ aa k * aa b := by
    intro k b
    simp only [c]
    split_ifs with h1 h2
    · rw [star_neg, herm]
      exact negm (by rw [mul_comm]; exact hff b k)
    · subst h2
      rw [star_neg, star_mul', herm, ← hx', mul_comm (S.hT (f k) (f k)) (x' : E)]
      exact negm (intm x' (hff k k))
    · rw [star_zero]
      exact zerom
  have hsum : ∀ a b, S.hT (f a) (f b) + c a b + star (c b a) = 0 := by
    intro a b
    rcases lt_trichotomy a b with hab | hab | hab
    · have h1 : ¬ b < a := not_lt.2 hab.le
      have h2 : b ≠ a := hab.ne'
      simp [c, hab, h1, h2]
    · subst hab
      simp only [c, lt_irrefl, ↓reduceIte]
      rw [star_neg, star_mul', herm]
      have h3 : S.hT (f a) (f a) * (x : E) + S.hT (f a) (f a) * star (x : E) = S.hT (f a) (f a) := by
        rw [← mul_add, hx, mul_one]
      linear_combination -h3
    · have h1 : ¬ a < b := not_lt.2 hab.le
      have h2 : a ≠ b := hab.ne'
      simp [c, hab, h1, h2, herm]
  refine ⟨f', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b
    simp [f', map_sum, F0.e_iso, hF.1]
  · intro b
    simp [f', map_sum, F0.z_orth, hF.2.1]
  · intro b l hl
    have hexp : S.hT (f' b) l = S.hT (f b) l + ∑ k, star (c k b) * S.hT (F0.e k) l := by
      simp [f', map_sum, starRingEnd_apply]
    rw [hexp]
    exact addm (hF.2.2 b l hl) (summ _ (fun k => hprod k b _ _ (hc_mem k b) (hE k l hl)))
  · intro a b
    have h := hsum a b
    simp [f', map_sum, hfe, hF.1, F0.e_iso, Finset.sum_ite_eq', starRingEnd_apply]
    linear_combination h
end PI.SRW

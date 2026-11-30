-- Prove2me | solution 1 for GlobalTheory.HeckeVal.exists_pow_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:57.235831+00:00
-- url     : https://prove2.me/submissions/2e014f71-aec4-4394-946d-3a2760c1034e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal
variable {E A : Type} [Field E] [NumberField E] [CommRing A] (ι : E →+* A) (S : Subring A)
namespace GlobalTheory.HeckeVal
theorem _root_.solution (hint : ∀ e, IsIntegral ℤ e → ι e ∈ S)
    (hden : ∀ x : A, ∃ n : ℕ, 0 < n ∧ (n : A) * x ∈ S)
    (happ : ∀ n : ℕ, 0 < n → ∀ s ∈ S, ∃ r, IsIntegral ℤ r ∧ ∃ w ∈ S, s = ι r + (n : A) * w)
    (x : Aˣ) : ∃ (h : ℕ) (b : Eˣ) (u : Aˣ), 0 < h ∧ (u : A) ∈ S ∧ ((u⁻¹ : Aˣ) : A) ∈ S ∧
      x ^ h = Units.map ι.toMonoidHom b * u := by
  obtain ⟨n, hn, hnx⟩ := hden x
  obtain ⟨m, hm, hmx⟩ := hden ((x⁻¹ : Aˣ) : A)
  let φ : 𝓞 E →+* S := (ι.comp (algebraMap (𝓞 E) E)).codRestrict S
    (fun r => hint _ r.isIntegral_coe)
  let z : S := ⟨_, hnx⟩
  let I : Ideal (𝓞 E) := (Ideal.span {z}).comap φ
  have hMz : ((m * n : ℕ) : S) ∈ Ideal.span {z} := by
    refine Ideal.mem_span_singleton'.2 ⟨⟨_, hmx⟩, Subtype.ext ?_⟩
    show (m : A) * ((x⁻¹ : Aˣ) : A) * ((n : A) * x) = (((m * n : ℕ) : S) : A)
    have := x.inv_mul
    push_cast
    linear_combination (m : A) * n * this
  have hMI : ((m * n : ℕ) : 𝓞 E) ∈ I := by
    show φ _ ∈ Ideal.span {z}
    rwa [map_natCast]
  have hI : I ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hMI
    exact (Nat.cast_ne_zero.2 (Nat.mul_pos hm hn).ne') hMI
  have hmap : I.map φ = Ideal.span {z} := by
    refine le_antisymm Ideal.map_comap_le ?_
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨r, hr, w, hw, e⟩ := happ (m * n) (Nat.mul_pos hm hn) _ hnx
    have e' : z = φ ⟨r, hr⟩ + ((m * n : ℕ) : S) * ⟨w, hw⟩ := Subtype.ext (by
      show (n : A) * x = ι r + (((m * n : ℕ) : S) : A) * w
      rw [e]; simp)
    have hrI : (⟨r, hr⟩ : 𝓞 E) ∈ I := by
      show φ _ ∈ Ideal.span {z}
      rw [show φ ⟨r, hr⟩ = z - ((m * n : ℕ) : S) * ⟨w, hw⟩ by rw [e']; ring]
      exact sub_mem (Ideal.mem_span_singleton_self z) (Ideal.mul_mem_right _ _ hMz)
    rw [e']
    refine add_mem (Ideal.mem_map_of_mem _ hrI) (Ideal.mul_mem_right _ _ ?_)
    have := Ideal.mem_map_of_mem φ hMI
    rwa [map_natCast] at this
  have hI0 : I ∈ nonZeroDivisors (Ideal (𝓞 E)) := mem_nonZeroDivisors_of_ne_zero hI
  set h := Fintype.card (ClassGroup (𝓞 E)) with hh
  have h1 : ClassGroup.mk0 ((⟨I, hI0⟩ : nonZeroDivisors (Ideal (𝓞 E))) ^ h) = 1 := by
    rw [map_pow, pow_card_eq_one]
  obtain ⟨s, hs⟩ : (I ^ h).IsPrincipal := (ClassGroup.mk0_eq_one_iff (pow_mem hI0 h)).1 h1
  have hs' : I ^ h = Ideal.span {s} := hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h hI (by rw [hs']; simp)
  have hsp : Ideal.span {z ^ h} = Ideal.span {φ s} := by
    rw [← Ideal.span_singleton_pow, ← hmap, ← Ideal.map_pow, hs', Ideal.map_span,
      Set.image_singleton]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hsp ▸ Ideal.mem_span_singleton_self (z ^ h))
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.1 (hsp.symm ▸ Ideal.mem_span_singleton_self (φ s))
  have ha1 : (a : A) * ι s = ((n : A) * x) ^ h := congrArg Subtype.val ha
  have ha2 : (a' : A) * ((n : A) * x) ^ h = ι s := congrArg Subtype.val ha'
  have hnE : (n : E) ^ h ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne')
  have hsE : (s : E) ≠ 0 := by simpa using hs0
  have hnu : IsUnit ((n : A) ^ h) := by
    have := (IsUnit.mk0 _ hnE).map ι
    simpa using this
  let b : Eˣ := Units.mk0 ((s : E) / (n : E) ^ h) (div_ne_zero hsE hnE)
  have hb : ι s = (n : A) ^ h * ι b := by
    have : (s : E) = (n : E) ^ h * (b : E) := by
      simp only [b, Units.val_mk0]; field_simp
    rw [this]; simp
  let B : Aˣ := Units.map ι.toMonoidHom b
  have hB : (B : A) = ι b := rfl
  have e1 : ((x ^ h : Aˣ) : A) = B * a := by
    apply hnu.mul_left_cancel
    rw [hB, Units.val_pow_eq_pow_val, ← mul_pow, ← ha1, hb]; ring
  have e2 : (B : A) = ((x ^ h : Aˣ) : A) * a' := by
    apply hnu.mul_left_cancel
    rw [hB, ← hb, Units.val_pow_eq_pow_val, ← ha2]; ring
  refine ⟨h, b, B⁻¹ * x ^ h, Fintype.card_pos, ?_, ?_, by simp [B]⟩
  · rw [Units.val_mul, e1, ← mul_assoc, Units.inv_mul, one_mul]; exact a.2
  · rw [mul_inv_rev, inv_inv, Units.val_mul, e2, ← mul_assoc, Units.inv_mul, one_mul]; exact a'.2
end GlobalTheory.HeckeVal

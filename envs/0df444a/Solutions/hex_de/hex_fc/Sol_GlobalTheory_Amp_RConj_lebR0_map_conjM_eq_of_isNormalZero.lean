-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.lebR0_map_conjM_eq_of_isNormalZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:17:08.138362+00:00
-- url     : https://prove2.me/submissions/2e057192-8c3e-4ed0-893a-8c7580160c2f

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Theorems.hex_51.hex_98.Thm_GlobalTheory_Amp_RConj_mulVec_mp
import Theorems.hex_a0.hex_92.Thm_GlobalTheory_Amp_RConj_normSq_det_of_mem
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_Amp_RConj_isUnit_upper
import Theorems.hex_23.hex_80.Thm_GlobalTheory_Amp_RConj_upperIn_ne
import Theorems.hex_97.hex_ad.Thm_GlobalTheory_Amp_RConj_conj_u
import Theorems.hex_f0.hex_00.Thm_GlobalTheory_Amp_RConj_alg
import Theorems.hex_6d.hex_f0.Thm_GlobalTheory_Amp_RConj_conj_p
import Theorems.hex_cb.hex_c4.Thm_GlobalTheory_Amp_RConj_isUnit_det_of_mem
import Theorems.hex_48.hex_31.Thm_GlobalTheory_Amp_RConj_exists_blocks
import Theorems.hex_d9.hex_04.Thm_GlobalTheory_Amp_RConj_exists_phi
import Theorems.hex_37.hex_b0.Thm_GlobalTheory_Amp_RConj_continuous_rEl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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


section
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
section
variable (u : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (m n : Fin (k + 1))
end
private lemma perm_weighted_mul_apply {r j : ℕ} (σ : Equiv.Perm (Fin r)) (P A : Matrix (Fin r) (Fin r) ℂ) (f : Fin r → ℂ)
    (hP : ∀ a b, P a b = if a.val < j ∧ b = σ a then f a else 0) (a b : Fin r) :
    (P * A) a b = if a.val < j then f a * A (σ a) b else 0 := by
  rw [Matrix.mul_apply]
  by_cases ha : a.val < j
  · simp [hP, ha]
  · simp [hP, ha]
private lemma mul_perm_weighted_conjTranspose_apply {r j : ℕ} (σ : Equiv.Perm (Fin r)) (P A : Matrix (Fin r) (Fin r) ℂ) (f : Fin r → ℂ)
    (hP : ∀ a b, P a b = if a.val < j ∧ b = σ a then f a else 0) (a b : Fin r) :
    (A * Pᴴ) a b = if b.val < j then A a (σ b) * star (f b) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hb : b.val < j
  · rw [if_pos hb, Finset.sum_eq_single (σ b)]
    · simp [Matrix.conjTranspose_apply, hP, hb]
    · intro d _ hd
      simp [Matrix.conjTranspose_apply, hP, hd]
    · simp
  · simp [Matrix.conjTranspose_apply, hP, hb]
private lemma perm_weighted_conjTranspose_mul_apply {r j : ℕ} (σ : Equiv.Perm (Fin r)) (s1 : ∀ a, (σ a).val < j ↔ a.val < j)
    (P A : Matrix (Fin r) (Fin r) ℂ) (f : Fin r → ℂ)
    (hP : ∀ a b, P a b = if a.val < j ∧ b = σ a then f a else 0) (a b : Fin r) :
    (Pᴴ * A) a b = if a.val < j then star (f (σ.symm a)) * A (σ.symm a) b else 0 := by
  have h' : (σ.symm a).val < j ↔ a.val < j := by simpa using (s1 (σ.symm a)).symm
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm a)]
  · by_cases ha : a.val < j
    · simp [Matrix.conjTranspose_apply, hP, ha, h']
    · simp [Matrix.conjTranspose_apply, hP, ha, h']
  · intro c _ hc
    have hne : a ≠ σ c := fun h => hc (by rw [h, Equiv.symm_apply_apply])
    simp [Matrix.conjTranspose_apply, hP, hne]
  · simp
end GlobalTheory.Amp.RConj
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution : ∀ (k r j : ℕ) (hj : j ≤ r) (z z' : (Fin (2 * r + k + 1) → ℂ)), ∀ (g₀ : Mat k r) (β : Fin r → ℕ) (c : ℂ), inWb k r z → inWb k r z' → 0 < Tz k r z → IsNormal0 k r hj β c z z' g₀ → (lebR0 k r j β).map (conjM g₀) = lebR0 k r j β := by
  intro k r j hj z z' g₀ β c _ _ _ hN
  obtain ⟨σ, t, M, s1, s2, s3, s4, hM, hB⟩ := exists_blocks hj hN
  set Ym : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => if a.val < j ∧ b = σ a then (star (t a))⁻¹ else 0 with hYm
  set Zm : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => if a.val < j ∧ b = σ a then t a else 0 with hZm
  have hYP : ∀ a b, Ym a b = if a.val < j ∧ b = σ a then (star (t a))⁻¹ else 0 := fun _ _ => rfl
  have hZP : ∀ a b, Zm a b = if a.val < j ∧ b = σ a then t a else 0 := fun _ _ => rfl
  have hc : ‖c‖ = 1 := hN.2.1
  have hβ : ∀ a b : Fin r, β a = β b → (a.val < j ↔ b.val < j) := by
    intro a b hab
    have h5 := hN.2.2.2.2.1
    constructor
    · intro ha
      by_contra hb
      have := (h5 a b (not_lt.mp hb)).1 hab
      omega
    · intro hb
      by_contra ha
      have := (h5 b a (not_lt.mp ha)).1 hab.symm
      omega
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_phi hβ σ t s1 s2 s3 s4
  have hF : (Fj r j)ᴴ = Fj r j := by
    ext a b
    simp only [Fj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; split_ifs <;> simp
    · simp [hab, Ne.symm hab]
  have hFF : Fj r j * Fj r j = Fj r j := by
    simp only [Fj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    split_ifs <;> simp
  have hFY : Fj r j * Ym = 0 := by
    ext a b
    simp only [Fj, Matrix.diagonal_mul, hYP, Matrix.zero_apply]
    by_cases ha : a.val < j
    · have : ¬ j ≤ a.val := by omega
      simp [this]
    · simp [ha]
  have hFZ : Fj r j * Zm = 0 := by
    ext a b
    simp only [Fj, Matrix.diagonal_mul, hZP, Matrix.zero_apply]
    by_cases ha : a.val < j
    · have : ¬ j ≤ a.val := by omega
      simp [this]
    · simp [ha]
  have hYF : Ym * Fj r j = 0 := by
    ext a b
    simp only [Fj, Matrix.mul_diagonal, hYP, Matrix.zero_apply]
    by_cases ha : a.val < j
    · by_cases hb : b = σ a
      · subst hb
        have : ¬ j ≤ (σ a).val := by have := (s1 a).2 ha; omega
        simp [this]
      · simp [hb]
    · simp [ha]
  have hZF : Zm * Fj r j = 0 := by
    ext a b
    simp only [Fj, Matrix.mul_diagonal, hZP, Matrix.zero_apply]
    by_cases ha : a.val < j
    · by_cases hb : b = σ a
      · subst hb
        have : ¬ j ≤ (σ a).val := by have := (s1 a).2 ha; omega
        simp [this]
      · simp [hb]
    · simp [ha]
  have hYZ : Ymᴴ * Zm = 1 - Fj r j := by
    ext a b
    rw [perm_weighted_conjTranspose_mul_apply σ s1 Ym Zm _ hYP, hZP]
    have h' : (σ.symm a).val < j ↔ a.val < j := by simpa using (s1 (σ.symm a)).symm
    simp only [Matrix.sub_apply, Matrix.one_apply, Fj, Matrix.diagonal_apply, Equiv.apply_symm_apply, h']
    by_cases ha : a.val < j
    · have ht := s3 _ ((h').2 ha)
      by_cases hab : b = a
      · subst hab; simp [ha, ht, not_le.mpr ha]
      · simp [ha, hab, Ne.symm hab]
    · have hja : j ≤ a.val := by omega
      by_cases hab : a = b
      · subst hab; simp [ha, hja]
      · simp [ha, hab]
  have hZY : Ym * Zmᴴ = 1 - Fj r j := by
    ext a b
    rw [mul_perm_weighted_conjTranspose_apply σ Zm Ym _ hZP, hYP]
    simp only [Matrix.sub_apply, Matrix.one_apply, Fj, Matrix.diagonal_apply]
    by_cases hb : b.val < j
    · have ht := s3 _ hb
      by_cases hab : a = b
      · subst hab; simp [hb, ht, not_le.mpr hb]
      · have : ¬ (σ b = σ a) := fun h => hab (σ.injective h).symm
        simp [hb, hab, this]
    · have hjb : j ≤ b.val := by omega
      by_cases hab : a = b
      · subst hab; simp [hb, hjb]
      · simp [hb, hab]
  have huF : ∀ x : UTin β → ℂ, upperIn β x * Fj r j = Fj r j * upperIn β x := by
    intro x
    ext a b
    simp only [Fj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : β a = β b
    · have hiff := hβ a b hab
      by_cases ha : j ≤ a.val
      · have hb : j ≤ b.val := by
          by_contra h
          exact absurd (hiff.2 (by omega)) (by omega)
        simp [ha, hb]
      · have hb : ¬ j ≤ b.val := by
          intro h
          exact absurd (hiff.1 (by omega)) (by omega)
        simp [ha, hb]
    · rw [upperIn_ne β x hab]; simp
  have hU : ∀ x : UTin β → ℂ, g₀ * uEmb k r (upperIn β x) = uEmb k r (upperIn β (Φ x)) * g₀ := by
    intro x
    have hu : IsUnit (upperIn β x).det := isUnit_upper _
    obtain ⟨h1, h2, h3, h4⟩ := alg c hu hF hFF hYZ hZY hFY hYF hFZ hZF (huF x)
    have key : Ym * ((upperIn β x)⁻¹)ᴴ * Zmᴴ + Fj r j * upperIn β x = upperIn β (Φ x) := by
      ext a b
      rw [hΦu, Matrix.add_apply, Matrix.mul_assoc, perm_weighted_mul_apply σ Ym _ _ hYP,
        mul_perm_weighted_conjTranspose_apply σ Zm _ _ hZP]
      simp only [Fj, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
      by_cases ha : a.val < j <;> by_cases hb : b.val < j <;> simp [ha, hb] <;> ring_nf <;> omega
    rw [← key]
    exact conj_u hB h1 h2 h3 h4
  have hZ0 : ∀ a b : Fin r, j ≤ a.val ∨ j ≤ b.val → Zm a b = 0 := by
    intro a b hab
    rw [hZP]
    split_ifs with h
    · obtain ⟨ha, rfl⟩ := h
      have := (s1 a).2 ha
      omega
    · rfl
  let L : PTop k r j → PTop k r j := fun q => (fun a => star c • M *ᵥ q.1 a, q.2)
  have hP : ∀ q : PTop k r j, g₀ * pTop k r j q = pTop k r j (L q) * g₀ := by
    intro q
    have e1 : pTop k r j q = pEl k r (fun a => if h : j ≤ a.val then q.1 ⟨a, h⟩ else 0)
        (skewM (fun p => if h : j ≤ p.1.1.val then q.2.1 ⟨p, h⟩ else 0) (fun a => if h : j ≤ a.val then q.2.2 ⟨a, h⟩ else 0)) := rfl
    have e2 : pTop k r j (L q) = pEl k r (fun a => star c • M *ᵥ (if h : j ≤ a.val then q.1 ⟨a, h⟩ else 0))
        (skewM (fun p => if h : j ≤ p.1.1.val then q.2.1 ⟨p, h⟩ else 0) (fun a => if h : j ≤ a.val then q.2.2 ⟨a, h⟩ else 0)) := by
      simp only [pTop, pOf, L]
      congr 1
      funext a
      split_ifs <;> simp
    rw [e1, e2]
    refine conj_p hB hc hM hZ0 _ _ ?_ ?_
    · intro a ha
      rw [dif_neg (by omega)]
    · intro a b hab
      simp only [skewM]
      by_cases h1 : a < b
      · have ha : ¬ j ≤ a.val := by
          have := Fin.lt_iff_val_lt_val.mp h1
          omega
        simp [h1, ha]
      · by_cases h2 : b < a
        · have hb : ¬ j ≤ b.val := by
            have := Fin.lt_iff_val_lt_val.mp h2
            omega
          simp [h1, h2, hb]
        · have hab' : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          subst hab'
          have ha : ¬ j ≤ a.val := by omega
          simp [ha]
  have hLmp : MeasurePreserving L volume volume := by
    have hdet : Complex.normSq (star c • M).det = 1 := by
      have hs : Complex.normSq (star c) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_star, hc]
        norm_num
      rw [Matrix.det_smul, map_mul, map_pow, hs, one_pow, one_mul, normSq_det_of_mem hM]
    have h0 : MeasurePreserving (fun v : Fin (k + 1) → ℂ => (star c • M) *ᵥ v) volume volume := mulVec_mp hdet
    have e : (fun v : Fin (k + 1) → ℂ => (star c • M) *ᵥ v) = fun v => star c • M *ᵥ v := by
      funext v i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have h1 : MeasurePreserving (fun v : Fin (k + 1) → ℂ => star c • M *ᵥ v) volume volume := e ▸ h0
    have h2 : MeasurePreserving (fun B : {a : Fin r // j ≤ a.val} → Fin (k + 1) → ℂ => fun a => star c • M *ᵥ B a)
        volume volume := by
      simpa [volume_pi] using measurePreserving_pi (fun _ => (volume : Measure (Fin (k + 1) → ℂ)))
        (fun _ => (volume : Measure (Fin (k + 1) → ℂ))) (fun _ => h1)
    have h3 := h2.prod (MeasurePreserving.id (volume : Measure (({p : UT r // j ≤ p.1.1.val} → ℂ) × ({a : Fin r // j ≤ a.val} → ℝ))))
    exact h3
  haveI : SFinite (volume : Measure (PTop k r j)) := by
    haveI : SFinite ((volume : Measure ({p : UT r // j ≤ p.1.1.val} → ℂ)).prod
      (volume : Measure ({a : Fin r // j ≤ a.val} → ℝ))) := inferInstance
    haveI : SFinite (volume : Measure ({a : Fin r // j ≤ a.val} → Fin (k + 1) → ℂ)) := inferInstance
    exact (inferInstance : SFinite ((volume : Measure ({a : Fin r // j ≤ a.val} → Fin (k + 1) → ℂ)).prod
      ((volume : Measure ({p : UT r // j ≤ p.1.1.val} → ℂ)).prod (volume : Measure ({a : Fin r // j ≤ a.val} → ℝ)))))
  haveI : OpensMeasurableSpace ((UTin β → ℂ) × PTop k r j) := by
    haveI : OpensMeasurableSpace (({p : UT r // j ≤ p.1.1.val} → ℂ) × ({a : Fin r // j ≤ a.val} → ℝ)) := inferInstance
    haveI : OpensMeasurableSpace (PTop k r j) := inferInstance
    infer_instance
  let Ψ : (UTin β → ℂ) × PTop k r j → (UTin β → ℂ) × PTop k r j := fun q => (Φ q.1, L q.2)
  have hΨ : MeasurePreserving Ψ (volume.prod volume) (volume.prod volume) := hΦ.prod hLmp
  have hg : IsUnit g₀.det := isUnit_det_of_mem hN.1
  have hcomp : (conjM g₀) ∘ (fun q => Matrix.of.symm (rEl k r j β q)) = (fun q => Matrix.of.symm (rEl k r j β q)) ∘ Ψ := by
    funext q
    simp only [Function.comp, conjM, rEl, Equiv.apply_symm_apply]
    show g₀ * (uEmb k r (upperIn β q.1) * pTop k r j q.2) * g₀⁻¹ = uEmb k r (upperIn β (Φ q.1)) * pTop k r j (L q.2)
    rw [← Matrix.mul_assoc, hU, Matrix.mul_assoc (uEmb k r (upperIn β (Φ q.1))) g₀, hP, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hg, Matrix.mul_one]
  have hmR : Measurable fun q : (UTin β → ℂ) × PTop k r j => Matrix.of.symm (rEl k r j β q) :=
    have hcR : Continuous fun q : (UTin β → ℂ) × PTop k r j => Matrix.of.symm (rEl k r j β q) := continuous_rEl j β
    hcR.measurable
  have hmC : Measurable (conjM (k := k) (r := r) g₀) := by
    have hc2 : Continuous fun x : Mt k r => Matrix.of x := continuous_id
    have hc3 : Continuous (conjM (k := k) (r := r) g₀) := by
      unfold conjM
      exact (continuous_const.matrix_mul hc2).matrix_mul continuous_const
    exact hc3.measurable
  unfold lebR0
  rw [Measure.volume_eq_prod, Measure.map_map hmC hmR, hcomp, ← Measure.map_map hmR hΨ.measurable, hΨ.map_eq]
end GlobalTheory.Amp.RConj

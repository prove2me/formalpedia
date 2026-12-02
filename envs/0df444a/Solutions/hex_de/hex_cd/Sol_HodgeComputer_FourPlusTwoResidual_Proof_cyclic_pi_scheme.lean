-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_pi_scheme
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:13:30.601257+00:00
-- url     : https://prove2.me/submissions/41f95cee-44ff-4367-9eb6-3e63badd2c25

import Definitions.hex_8a.hex_df.Def_HodgeComputerFPT_Cyclic_Global

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section PiSchemeProofs

private lemma awayι_eq_cast {A : Type u} [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {m : ℕ} (hm : 0 < m)
    {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (h : x = y) :
    Proj.awayι 𝒜 y hy hm =
      Spec.map (CommRingCat.ofHom (awayEquivOfEq (𝒜 := 𝒜) h).toRingHom) ≫
        Proj.awayι 𝒜 x hx hm := by
  subst h; simp [awayEquivOfEq, Spec.map_id]

private lemma projBasicOpenSecEquiv_awayEquivOfEq {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m : ℕ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (hm : 0 < m) (hxy : x = y)
    (z : ProjSecAway e₀ x) :
    projBasicOpenSecEquiv e₀ hy hm (awayEquivOfEq (𝒜 := 𝒜) hxy z : ProjSecAway e₀ y) =
      secRes (sProj e₀) (le_of_eq (congrArg (Proj.basicOpen 𝒜) hxy.symm))
        (projBasicOpenSecEquiv e₀ hx hm z) := by
  subst hxy
  change projBasicOpenSecEquiv e₀ hx hm z =
    secRes (sProj e₀) (le_refl _) (projBasicOpenSecEquiv e₀ hx hm z)
  rw [secRes_id]; rfl

private lemma awayι_comp_map_of_eq {A : Type u} [CommRing A] {σA : Type u} [SetLike σA A]
    [AddSubgroupClass σA A] (𝒜 : ℕ → σA) [GradedRing 𝒜]
    (φ : 𝒜 →+*ᵍ 𝒜) (hφ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {m : ℕ} (hm : 0 < m) {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (hxy : φ x = y) :
    Proj.awayι 𝒜 y hy hm ≫ Proj.map φ hφ =
      Spec.map (CommRingCat.ofHom (awayEquivOfEq (𝒜 := 𝒜) hxy).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ x)) ≫
        Proj.awayι 𝒜 x hx hm := by
  have h := Proj.awayι_comp_map φ hφ hm x hx
  subst hxy
  simpa [awayEquivOfEq, Spec.map_id] using h

private lemma away_cast_map_mk {A : Type u} [CommRing A] {σA : Type u} [SetLike σA A]
    [AddSubgroupClass σA A] (𝒜 : ℕ → σA) [GradedRing 𝒜] (φ : 𝒜 →+*ᵍ 𝒜)
    {d : ℕ} {f y : A} (hf : f ∈ 𝒜 d) (hy : y ∈ 𝒜 d) (hfy : φ f = y)
    {n : ℕ} (a : A) (ha : a ∈ 𝒜 (n • d)) :
    awayEquivOfEq (𝒜 := 𝒜) hfy
      (HomogeneousLocalization.Away.map φ f (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
    HomogeneousLocalization.Away.mk 𝒜 hy n (φ a) (φ.map_mem ha) := by
  subst hfy
  apply HomogeneousLocalization.val_injective
  simp [awayEquivOfEq, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]

section PiMorphisms

variable (K : Type u) [Field K] [CharZero K]
variable (H : MvPolynomial (Fin 4) K) (hH : H.IsHomogeneous 6)

lemma piTK_comp_sP3 : piTK K H hH ≫ sP3 K = sT K H hH := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  apply (tkOpen4Cover K H hH).hom_ext
  intro (i : Fin 4)
  change Proj.awayι (cyclicGrading K H) _ _ _ ≫ (piTK K H hH ≫ sP3 K) =
    Proj.awayι (cyclicGrading K H) _ _ _ ≫ sT K H hH
  rw [← Category.assoc, awayι_comp_piTK K H hH i, sP3, sT, sProj, sProj,
      Category.assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  rfl

lemma omegaTK_comp_piTK (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    omegaTK K H hH ζ hζ ≫ piTK K H hH = piTK K H hH := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  apply (tkOpen4Cover K H hH).hom_ext
  intro (i : Fin 4)
  change Proj.awayι (cyclicGrading K H) _ _ _ ≫ (omegaTK K H hH ζ hζ ≫ piTK K H hH) =
    Proj.awayι (cyclicGrading K H) _ _ _ ≫ piTK K H hH
  have hfix := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i)
  have hL := awayι_comp_map_of_eq (cyclicGrading K H) (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))
    Nat.zero_lt_one (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
    (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hfix
  rw [← Category.assoc, omegaTK, hL, Category.assoc, Category.assoc, awayι_comp_piTK K H hH i,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 1; congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) (mem_P3Grad_X K i)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  have h1 : HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
      (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha) =
      HomogeneousLocalization.Away.mk (cyclicGrading K H) (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
        n (ofBaseGraded K H a) ((ofBaseGraded K H).map_mem ha) := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
  rw [h1]
  change awayEquivOfEq (𝒜 := cyclicGrading K H) hfix
      (HomogeneousLocalization.Away.map (omegaGraded K H ζ hζ) _ _) = _
  rw [away_cast_map_mk (cyclicGrading K H) (omegaGraded K H ζ hζ)
    (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
    (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hfix]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk, omegaGraded_ofBaseGraded]

lemma omegaTK_comp_sT (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    omegaTK K H hH ζ hζ ≫ sT K H hH = sT K H hH := by
  rw [← piTK_comp_sP3 K H hH, ← Category.assoc, omegaTK_comp_piTK K H hH ζ hζ]

lemma sigmaTK_comp_piTK (hσH : sigmaP3Poly K H = H) :
    sigmaTK K H hH hσH ≫ piTK K H hH = piTK K H hH ≫ sigmaP3 K := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  apply (tkOpen4Cover K H hH).hom_ext
  intro (i : Fin 4)
  change Proj.awayι (cyclicGrading K H) _ _ _ ≫ (sigmaTK K H hH hσH ≫ piTK K H hH) =
    Proj.awayι (cyclicGrading K H) _ _ _ ≫ (piTK K H hH ≫ sigmaP3 K)
  have hX_s : sigmaP3Graded K (MvPolynomial.X i) = if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i := by
    change sigmaP3Poly K (MvPolynomial.X i) = _; simp [sigmaP3Poly]
  have ha_comm : ∀ a : MvPolynomial (Fin 4) K,
      sigmaGraded K H hσH (ofBaseGraded K H a) = ofBaseGraded K H (sigmaP3Graded K a) := fun a => by
    apply CubicExt.ext <;> simp [sigmaGraded, sigmaCubicAut, ofBaseGraded, sigmaP3Graded, CubicExt.ofBase]
  have hX_T : sigmaGraded K H hσH (ofBaseGraded K H (MvPolynomial.X i)) =
      if i.val < 2 then ofBaseGraded K H (MvPolynomial.X i)
      else -ofBaseGraded K H (MvPolynomial.X i) := by
    rw [ha_comm, hX_s]
    split_ifs <;> [rfl; exact map_neg (ofBaseGraded K H) _]
  by_cases hi : i.val < 2
  · have hP : sigmaP3Graded K (MvPolynomial.X i) = MvPolynomial.X i := by rw [hX_s, if_pos hi]
    have hT : sigmaGraded K H hσH (ofBaseGraded K H (MvPolynomial.X i)) =
        ofBaseGraded K H (MvPolynomial.X i) := by rw [hX_T, if_pos hi]
    have hL1 := awayι_comp_map_of_eq (cyclicGrading K H) (sigmaGraded K H hσH)
      (irrelevant_le_map_of_graded_bij (sigmaGraded K H hσH) (sigmaGraded_bijective K H hσH))
      Nat.zero_lt_one (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
      (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hT
    have hR1 := awayι_comp_map_of_eq (P3Grad K) (sigmaP3Graded K)
      (irrelevant_le_map_of_graded_bij (sigmaP3Graded K) (sigmaP3Graded_bijective K))
      Nat.zero_lt_one (mem_P3Grad_X K i) (mem_P3Grad_X K i) hP
    rw [← Category.assoc, sigmaTK, hL1, Category.assoc, Category.assoc, awayι_comp_piTK K H hH i,
        ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    conv_rhs =>
      rw [← Category.assoc, awayι_comp_piTK K H hH i, Category.assoc, sigmaP3, hR1,
          ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 1; congr 1
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) (mem_P3Grad_X K i)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    have hLval : (awayEquivOfEq (𝒜 := cyclicGrading K H) hT)
        (HomogeneousLocalization.Away.map (sigmaGraded K H hσH)
          (ofBaseGraded K H (MvPolynomial.X i))
          (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
            (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha))) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) n
          (sigmaGraded K H hσH (ofBaseGraded K H a)) ((sigmaGraded K H hσH).map_mem ((ofBaseGraded K H).map_mem ha)) := by
      have h1 : HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
          (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha) =
          HomogeneousLocalization.Away.mk (cyclicGrading K H)
            (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) n
            (ofBaseGraded K H a) ((ofBaseGraded K H).map_mem ha) := by
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
      rw [h1]
      exact away_cast_map_mk (cyclicGrading K H) (sigmaGraded K H hσH)
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hT
        (ofBaseGraded K H a) ((ofBaseGraded K H).map_mem ha)
    have hRval : HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
        ((awayEquivOfEq (𝒜 := P3Grad K) hP)
          (HomogeneousLocalization.Away.map (sigmaP3Graded K) (MvPolynomial.X i)
            (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha))) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) n
          (ofBaseGraded K H (sigmaP3Graded K a)) ((ofBaseGraded K H).map_mem ((sigmaP3Graded K).map_mem ha)) := by
      rw [away_cast_map_mk (P3Grad K) (sigmaP3Graded K) (mem_P3Grad_X K i)
        (mem_P3Grad_X K i) hP a ha]
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
    change (awayEquivOfEq (𝒜 := cyclicGrading K H) hT) _ =
      HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i) ((awayEquivOfEq (𝒜 := P3Grad K) hP) _)
    rw [hLval, hRval]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.val_mk, ha_comm a]
  · have hP : sigmaP3Graded K (MvPolynomial.X i) = -MvPolynomial.X i := by rw [hX_s, if_neg hi]
    have hP' : sigmaP3Graded K (-MvPolynomial.X i) = MvPolynomial.X i := by
      rw [map_neg, hP, neg_neg]
    have hT : sigmaGraded K H hσH (ofBaseGraded K H (MvPolynomial.X i)) =
        -ofBaseGraded K H (MvPolynomial.X i) := by rw [hX_T, if_neg hi]
    have hT' : sigmaGraded K H hσH (-ofBaseGraded K H (MvPolynomial.X i)) =
        ofBaseGraded K H (MvPolynomial.X i) := by
      rw [map_neg, hT, neg_neg]
    have hneg_mem_T : (-1 : CubicExt H) ∈ cyclicGrading K H 0 :=
      neg_mem (SetLike.one_mem_graded (A := cyclicGrading K H))
    have hneg_mem_P : (-1 : MvPolynomial (Fin 4) K) ∈ P3Grad K 0 :=
      neg_mem (SetLike.one_mem_graded (A := P3Grad K))
    have hneg_eq_T : -ofBaseGraded K H (MvPolynomial.X i) =
        ofBaseGraded K H (MvPolynomial.X i) * (-1) := by ring
    have hneg_eq_P : -MvPolynomial.X i = MvPolynomial.X i * (-1 : MvPolynomial (Fin 4) K) := by ring
    have haway_neg_T : Proj.awayι (cyclicGrading K H) (-ofBaseGraded K H (MvPolynomial.X i))
          (neg_mem (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))) Nat.zero_lt_one =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap (cyclicGrading K H) hneg_mem_T hneg_eq_T)) ≫
          Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
            (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one :=
      (Proj.SpecMap_awayMap_awayι (cyclicGrading K H)
        (f_deg := ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
        (hm := Nat.zero_lt_one) (g_deg := hneg_mem_T) (hx := hneg_eq_T)).symm
    have haway_neg_P : Proj.awayι (P3Grad K) (-MvPolynomial.X i)
          (neg_mem (mem_P3Grad_X K i)) Nat.zero_lt_one =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap (P3Grad K) hneg_mem_P hneg_eq_P)) ≫
          Proj.awayι (P3Grad K) (MvPolynomial.X i) (mem_P3Grad_X K i) Nat.zero_lt_one :=
      (Proj.SpecMap_awayMap_awayι (P3Grad K)
        (f_deg := mem_P3Grad_X K i)
        (hm := Nat.zero_lt_one) (g_deg := hneg_mem_P) (hx := hneg_eq_P)).symm
    have hL1 := awayι_comp_map_of_eq (cyclicGrading K H) (sigmaGraded K H hσH)
      (irrelevant_le_map_of_graded_bij (sigmaGraded K H hσH) (sigmaGraded_bijective K H hσH))
      Nat.zero_lt_one (neg_mem (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)))
      (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hT'
    have hR1 := awayι_comp_map_of_eq (P3Grad K) (sigmaP3Graded K)
      (irrelevant_le_map_of_graded_bij (sigmaP3Graded K) (sigmaP3Graded_bijective K))
      Nat.zero_lt_one (neg_mem (mem_P3Grad_X K i)) (mem_P3Grad_X K i) hP'
    rw [← Category.assoc, sigmaTK, hL1, Category.assoc, Category.assoc, haway_neg_T, Category.assoc,
        awayι_comp_piTK K H hH i, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    conv_rhs =>
      rw [← Category.assoc, awayι_comp_piTK K H hH i, Category.assoc, sigmaP3, hR1,
          haway_neg_P, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 1; congr 1
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) (mem_P3Grad_X K i)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    have hL_step : HomogeneousLocalization.awayMap (cyclicGrading K H) hneg_mem_T hneg_eq_T
        (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
          (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha)) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          (neg_mem (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))) n
          (ofBaseGraded K H a * (-1 : CubicExt H) ^ n) (by
            simpa [add_zero] using SetLike.mul_mem_graded ((ofBaseGraded K H).map_mem ha)
              (SetLike.pow_mem_graded n hneg_mem_T)) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
          HomogeneousLocalization.Away.val_mk]
    have hR_step : HomogeneousLocalization.awayMap (P3Grad K) hneg_mem_P hneg_eq_P
        (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha) =
        HomogeneousLocalization.Away.mk (P3Grad K) (neg_mem (mem_P3Grad_X K i)) n
          (a * (-1 : MvPolynomial (Fin 4) K) ^ n) (by
            simpa [add_zero] using SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hneg_mem_P)) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]
    rw [hL_step, hR_step]
    change awayEquivOfEq (𝒜 := cyclicGrading K H) hT' _ =
      HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
        (awayEquivOfEq (𝒜 := P3Grad K) hP' _)
    rw [away_cast_map_mk (cyclicGrading K H) (sigmaGraded K H hσH)
        (neg_mem (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)))
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hT' _ _,
      away_cast_map_mk (P3Grad K) (sigmaP3Graded K)
        (neg_mem (mem_P3Grad_X K i)) (mem_P3Grad_X K i) hP' _ _]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk,
      map_mul, map_pow, map_neg, map_one, ha_comm a]

lemma sigmaTK_comp_sT (hσH : sigmaP3Poly K H = H) :
    sigmaTK K H hH hσH ≫ sT K H hH = sT K H hH := by
  rw [← piTK_comp_sP3 K H hH, ← Category.assoc, sigmaTK_comp_piTK K H hH hσH,
      Category.assoc, sigmaP3_comp_sP3 K]

private lemma awayι_congr_deg {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {m₁ m₂ : ℕ} (hm : m₁ = m₂) {f : A}
    (h₁ : f ∈ 𝒜 m₁) (h₂ : f ∈ 𝒜 m₂) (hp₁ : 0 < m₁) (hp₂ : 0 < m₂) :
    Proj.awayι 𝒜 f h₁ hp₁ = Proj.awayι 𝒜 f h₂ hp₂ := by
  subst hm; rfl

private lemma awayι_comp_pi_abstract {A B : Type u} [CommRing A] [CommRing B]
    {σA σB : Type u} [SetLike σA A] [AddSubgroupClass σA A] [SetLike σB B] [AddSubgroupClass σB B]
    (𝒜 : ℕ → σA) (ℬ : ℕ → σB) [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (π : Proj ℬ ⟶ Proj 𝒜)
    {n : ℕ} (s : Fin n → A) (hs : ∀ i, s i ∈ 𝒜 1)
    (hcov : ⨆ i : Fin n, Proj.basicOpen ℬ (φ (s i)) = ⊤)
    (hpi_s : ∀ i : Fin n, Proj.awayι ℬ (φ (s i)) (φ.map_mem (hs i)) Nat.zero_lt_one ≫ π =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ (s i))) ≫
        Proj.awayι 𝒜 (s i) (hs i) Nat.zero_lt_one)
    {d : ℕ} (hd : 0 < d) (F : A) (hF : F ∈ 𝒜 d) :
    Proj.awayι ℬ (φ F) (φ.map_mem hF) hd ≫ π =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ F)) ≫
        Proj.awayι 𝒜 F hF hd := by
  let U := Proj.basicOpen ℬ (φ F)
  let eF := Proj.basicOpenIsoSpec ℬ (φ F) (φ.map_mem hF) hd
  rw [Proj.awayι, Category.assoc, Iso.inv_comp_eq]
  let hle : ∀ i : Fin n, Proj.basicOpen ℬ (φ F * φ (s i)) ≤ U :=
    fun i => Proj.basicOpen_mono ℬ _ _ ⟨φ (s i), rfl⟩
  let covU : U.toScheme.OpenCover :=
    { I₀ := Fin n
      X := fun i => (Proj.basicOpen ℬ (φ F * φ (s i))).toScheme
      f := fun i => (Proj ℬ).homOfLE (hle i)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun _ => inferInstance⟩
        have hx : x.1 ∈ ⨆ i : Fin n, Proj.basicOpen ℬ (φ (s i)) := by rw [hcov]; trivial
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
        have hmem : x.1 ∈ Proj.basicOpen ℬ (φ F * φ (s i)) := by
          rw [Proj.basicOpen_mul]; exact ⟨x.2, hi⟩
        refine ⟨i, ⟨⟨x.1, hmem⟩, ?_⟩⟩
        apply U.ι.isOpenEmbedding.injective
        change ((Proj ℬ).homOfLE (hle i) ≫ U.ι).base ⟨x.1, hmem⟩ = U.ι.base x
        rw [Scheme.homOfLE_ι]; rfl }
  apply covU.hom_ext
  intro (i : Fin n)
  let eFX := Proj.basicOpenIsoSpec ℬ (φ F * φ (s i))
    (SetLike.mul_mem_graded (φ.map_mem hF) (φ.map_mem (hs i)))
    (Nat.lt_of_lt_of_le hd (Nat.le_add_right d 1))
  rw [← cancel_epi eFX.inv]
  change eFX.inv ≫ ((Proj ℬ).homOfLE (hle i) ≫ U.ι ≫ π) =
    eFX.inv ≫ ((Proj ℬ).homOfLE (hle i) ≫ eF.hom ≫
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ F)) ≫
      Proj.awayι 𝒜 F hF hd)
  have hLHS : eFX.inv ≫ ((Proj ℬ).homOfLE (hle i) ≫ U.ι ≫ π) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ (φ.map_mem hF) (mul_comm _ _))) ≫
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ (s i))) ≫
      Proj.awayι 𝒜 (s i) (hs i) Nat.zero_lt_one := by
    rw [← Category.assoc ((Proj ℬ).homOfLE (hle i)), Scheme.homOfLE_ι]
    have haway : eFX.inv ≫ (Proj.basicOpen ℬ (φ F * φ (s i))).ι =
        Proj.awayι ℬ (φ F * φ (s i))
          (show φ F * φ (s i) ∈ ℬ (1 + d) by
            have hm := SetLike.mul_mem_graded (φ.map_mem hF) (φ.map_mem (hs i))
            rwa [Nat.add_comm] at hm)
          (by omega : 0 < 1 + d) :=
      awayι_congr_deg ℬ (Nat.add_comm d 1) _ _ _ _
    rw [← Category.assoc, haway]
    have hsp := Proj.SpecMap_awayMap_awayι ℬ
      (f_deg := φ.map_mem (hs i)) (hm := Nat.zero_lt_one)
      (g_deg := φ.map_mem hF) (hx := mul_comm (φ F) (φ (s i)))
    rw [← hsp, Category.assoc]
    congr 1
    exact hpi_s i
  have hRHS_step : eFX.inv ≫ (Proj ℬ).homOfLE (hle i) ≫ eF.hom =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ (φ.map_mem (hs i)) rfl)) := by
    rw [Iso.inv_comp_eq]
    exact (Proj.basicOpenToSpec_SpecMap_awayMap ℬ (g_deg := φ.map_mem (hs i)) (hx := rfl)).symm
  rw [hLHS, ← Spec.map_comp_assoc]
  conv_rhs =>
    rw [← Category.assoc eFX.inv, ← Category.assoc (eFX.inv ≫ _), Category.assoc eFX.inv,
        hRHS_step, ← Spec.map_comp_assoc]
  have hmul_eq : φ (F * s i) = φ F * φ (s i) := map_mul φ F (s i)
  let gFX : HomogeneousLocalization.Away 𝒜 (F * s i) →+*
      HomogeneousLocalization.Away ℬ (φ F * φ (s i)) :=
    (awayEquivOfEq (𝒜 := ℬ) hmul_eq).toRingHom.comp (HomogeneousLocalization.Away.map φ (F * s i))
  have hcast_mk : ∀ {x y : B} (hxy : x = y) {m : ℕ} (hx : x ∈ ℬ m)
      (hy : y ∈ ℬ m) (k : ℕ) (b : B) (hb : b ∈ ℬ (k • m)),
      (awayEquivOfEq (𝒜 := ℬ) hxy).toRingHom (HomogeneousLocalization.Away.mk ℬ hx k b hb) =
        HomogeneousLocalization.Away.mk ℬ hy k b hb := by
    intro x y hxy; subst hxy; intro _ _ _ _ _ _; rfl
  have hFX_mem : φ F * φ (s i) ∈ ℬ (d + 1) := SetLike.mul_mem_graded (φ.map_mem hF) (φ.map_mem (hs i))
  have hFX_mem' : φ F * φ (s i) ∈ ℬ (1 + d) := by rwa [Nat.add_comm] at hFX_mem
  have hL : CommRingCat.ofHom (HomogeneousLocalization.Away.map φ (s i)) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ (φ.map_mem hF) (mul_comm _ _)) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hF (mul_comm _ _)) ≫
      CommRingCat.ofHom gFX := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective 𝒜 (hs i)
    apply HomogeneousLocalization.val_injective
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, gFX]
    rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
        HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.map_mk,
        hcast_mk hmul_eq (φ.map_mem (by
          have := SetLike.mul_mem_graded hF (hs i); rwa [Nat.add_comm] at this)) hFX_mem',
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
    simp only [map_mul, map_pow]
    rfl
  have hR : CommRingCat.ofHom (HomogeneousLocalization.Away.map φ F) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ (φ.map_mem (hs i)) rfl) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 (hs i) rfl) ≫
      CommRingCat.ofHom gFX := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective 𝒜 hF
    apply HomogeneousLocalization.val_injective
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, gFX]
    rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
        HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.map_mk,
        hcast_mk hmul_eq (φ.map_mem (SetLike.mul_mem_graded hF (hs i))) hFX_mem,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
    simp only [map_mul, map_pow]
    rfl
  rw [hL, hR, Spec.map_comp_assoc, Spec.map_comp_assoc]
  have hp1 := Proj.SpecMap_awayMap_awayι 𝒜 (f_deg := hs i) (hm := Nat.zero_lt_one)
    (g_deg := hF) (hx := mul_comm F (s i))
  have hp2 := Proj.SpecMap_awayMap_awayι 𝒜 (f_deg := hF) (hm := hd)
    (g_deg := hs i) (hx := rfl)
  rw [hp1, hp2]
  congr 1

/-- General basic-open compatibility `awayι (ofBase F) ≫ piTK = Spec.map (Away.map ofBaseGraded F) ≫ awayι F`
for ANY homogeneous polynomial `F ∈ P3Grad K d` of positive degree `0 < d`. -/
lemma awayι_comp_piTK_general {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K d) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    Proj.awayι (cyclicGrading K H) (ofBaseGraded K H F) ((ofBaseGraded K H).map_mem hF) hd ≫
        piTK K H hH =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F)) ≫
        Proj.awayι (P3Grad K) F hF hd := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  exact awayι_comp_pi_abstract (P3Grad K) (cyclicGrading K H) (ofBaseGraded K H) (piTK K H hH)
    (fun i : Fin 4 => MvPolynomial.X i) (mem_P3Grad_X K) (iSup_tkOpen4_eq_top K H hH)
    (awayι_comp_piTK K H hH) hd F hF

/-- Helper: membership of `(Proj.awayι 𝒜 s).base y` in `Proj.basicOpen 𝒜 F`. -/
private lemma awayι_mem_basicOpen_iff {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {s : A} (hs : s ∈ 𝒜 1) {d : ℕ} (hd : 0 < d) {F : A} (hF : F ∈ 𝒜 d)
    (y : Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 s))) :
    (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈ Proj.basicOpen 𝒜 F ↔
      HomogeneousLocalization.Away.isLocalizationElem hs hF ∉ y.asIdeal := by
  have hinj : Function.Injective (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base :=
    (Proj.awayι 𝒜 s hs Nat.zero_lt_one).isOpenEmbedding.injective
  have hmem_s : (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈ Proj.basicOpen 𝒜 s := by
    rw [← Proj.opensRange_awayι 𝒜 s hs Nat.zero_lt_one]
    exact ⟨y, rfl⟩
  have h1 : (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈ Proj.basicOpen 𝒜 F ↔
      (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈ Proj.basicOpen 𝒜 (s * F) := by
    rw [Proj.basicOpen_mul]
    exact ⟨fun h => ⟨hmem_s, h⟩, fun h => h.2⟩
  rw [h1, ← Proj.opensRange_awayι 𝒜 (s * F) (SetLike.mul_mem_graded hs hF) (by omega)]
  change (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈
      Set.range (Proj.awayι 𝒜 (s * F) (SetLike.mul_mem_graded hs hF) (by omega)).base ↔ _
  rw [← Proj.SpecMap_awayMap_awayι 𝒜 (f_deg := hs) (hm := Nat.zero_lt_one) (g_deg := hF) (hx := rfl)]
  have hrange : (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈
      Set.range ((Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hF rfl)) ≫
        Proj.awayι 𝒜 s hs Nat.zero_lt_one).base) ↔
      y ∈ Set.range (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hF rfl))).base := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, hinj hw⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, rfl⟩
  rw [hrange]
  let _ : Algebra (HomogeneousLocalization.Away 𝒜 s) (HomogeneousLocalization.Away 𝒜 (s * F)) :=
    (HomogeneousLocalization.awayMap 𝒜 hF rfl).toAlgebra
  have _ : IsLocalization.Away (HomogeneousLocalization.Away.isLocalizationElem hs hF)
      (HomogeneousLocalization.Away 𝒜 (s * F)) :=
    HomogeneousLocalization.Away.isLocalization_mul hs hF rfl one_ne_zero
  have hcomap := PrimeSpectrum.localization_away_comap_range
    (HomogeneousLocalization.Away 𝒜 (s * F))
    (HomogeneousLocalization.Away.isLocalizationElem hs hF)
  change y ∈ Set.range (PrimeSpectrum.comap (HomogeneousLocalization.awayMap 𝒜 hF rfl)) ↔ _
  rw [show HomogeneousLocalization.awayMap 𝒜 hF rfl =
      algebraMap (HomogeneousLocalization.Away 𝒜 s) (HomogeneousLocalization.Away 𝒜 (s * F)) from rfl,
      hcomap]
  rfl

/-- Preimage of ANY basic open `D_+(F) ⊂ ℙ³_K` under `π : CyclicThreefold K H hH ⟶ ℙ³_K` is
`D_+(ofBase F) ⊂ CyclicThreefold K H hH`! -/
lemma piTK_preimage_basicOpen {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K d) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F =
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  ext x
  have hx : x ∈ ⨆ i : Fin 4, tkOpen4 K H hH i := by rw [iSup_tkOpen4_eq_top K H hH]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  rw [tkOpen4, ← Proj.opensRange_awayι (cyclicGrading K H) _
      (ofBase_mem_cyclicGrading K H (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one] at hi
  obtain ⟨y, rfl⟩ := hi
  change (piTK K H hH).base ((Proj.awayι (cyclicGrading K H) _ _ _).base y) ∈ Proj.basicOpen (P3Grad K) F ↔
    (Proj.awayι (cyclicGrading K H) _ _ _).base y ∈ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)
  have hpi : (piTK K H hH).base ((Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
      ((ofBaseGraded K H).map_mem (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one).base y) =
      (Proj.awayι (P3Grad K) (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X K i) Nat.zero_lt_one).base
        ((Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)))).base y) :=
    congrArg (fun f : Spec _ ⟶ P3 K => f.base y) (awayι_comp_piTK K H hH i)
  change (piTK K H hH).base ((Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
      ((ofBaseGraded K H).map_mem (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one).base y) ∈
      Proj.basicOpen (P3Grad K) F ↔
    (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
      ((ofBaseGraded K H).map_mem (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one).base y ∈
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)
  have hL := awayι_mem_basicOpen_iff (mem_P3Grad_X K i) hd hF
    ((Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)))).base y)
  have hR := awayι_mem_basicOpen_iff (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
    hd (ofBase_mem_cyclicGrading K H hF) y
  rw [hpi, hL]
  refine Iff.trans ?_ hR.symm
  change HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hF ∉
      Ideal.comap (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)) y.asIdeal ↔ _
  rw [Ideal.mem_comap]
  have helem : HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
      (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hF) =
      HomogeneousLocalization.Away.isLocalizationElem
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
        (ofBase_mem_cyclicGrading K H hF) := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.map_mk,
      HomogeneousLocalization.Away.val_mk]
  rw [helem]

lemma isAffineOpen_piTK_preimage_basicOpen {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K)
    (hF : F ∈ P3Grad K d) :
    IsAffineOpen (piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  rw [piTK_preimage_basicOpen K H hH hd F hF]
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) (ofBaseGraded K H F)
    ((ofBaseGraded K H).map_mem hF) hd

/-- Under `projBasicOpenSecEquiv`, pullback along `π : T ⟶ ℙ³` on `D_+(F) → D_+(ofBase F)`
is literally `projAwayMapGraded (ofBaseGraded K H) F`! -/
lemma projBasicOpenSecEquiv_piTK {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K d)
    (z : ProjSecAway (p3ZeroEquiv K) F) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    secPullback (piTK_comp_sP3 K H hH) (le_of_eq (piTK_preimage_basicOpen K H hH hd F hF).symm)
        (projBasicOpenSecEquiv (p3ZeroEquiv K) hF hd z) =
      projBasicOpenSecEquiv (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hF) hd
        (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
          (ofBaseGraded_zeroEquiv K H) F z) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have haway := awayι_comp_piTK_general K H hH hd F hF
  have hle : Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F) ≤
      piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F :=
    le_of_eq (piTK_preimage_basicOpen K H hH hd F hF).symm
  rw [Proj.awayι, Proj.awayι, Category.assoc,
      show (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).ι ≫ piTK K H hH =
        (piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
          (Proj.basicOpen (P3Grad K) F).ι by simp] at haway
  have hres : (Proj.basicOpenIsoSpec (cyclicGrading K H) (ofBaseGraded K H F)
        ((ofBaseGraded K H).map_mem hF) hd).inv ≫
      (piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F)) ≫
        (Proj.basicOpenIsoSpec (P3Grad K) F hF hd).inv :=
    (cancel_mono (Proj.basicOpen (P3Grad K) F).ι).mp (by simpa only [Category.assoc] using haway)
  have hsq : (piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
      Proj.basicOpenToSpec (P3Grad K) F =
      Proj.basicOpenToSpec (cyclicGrading K H) (ofBaseGraded K H F) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F)) := by
    rw [← Proj.basicOpenIsoSpec_hom (P3Grad K) F hF hd,
        ← Proj.basicOpenIsoSpec_hom (cyclicGrading K H) (ofBaseGraded K H F)
          ((ofBaseGraded K H).map_mem hF) hd,
        ← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
    exact hres
  have happ := congrArg (fun φ : (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).toScheme ⟶
      Spec (CommRingCat.of (HomogeneousLocalization.Away (P3Grad K) F)) => φ.appTop) hsq
  have hL : ((piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
      Proj.basicOpenToSpec (P3Grad K) F).appTop =
      (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (P3Grad K) F ≫
        (piTK K H hH).appLE (Proj.basicOpen (P3Grad K) F)
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).topIso.inv := by
    rw [Scheme.Hom.comp_appTop,
        show (Proj.basicOpenToSpec (P3Grad K) F).appTop = (Proj.basicOpenToSpec (P3Grad K) F).app ⊤ from rfl,
        Proj.basicOpenToSpec_app_top]
    simp only [Category.assoc]
    congr 2
    change (Proj.basicOpen (P3Grad K) F).topIso.inv ≫
        ((piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle).appTop =
      (piTK K H hH).appLE (Proj.basicOpen (P3Grad K) F)
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).topIso.inv
    have hres_app : ((piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle).appTop =
        (Proj.basicOpen (P3Grad K) F).topIso.hom ≫
          (piTK K H hH).appLE (Proj.basicOpen (P3Grad K) F)
            (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).topIso.inv :=
      Scheme.Hom.resLE_app_top (piTK K H hH) hle
    rw [hres_app, Iso.inv_hom_id_assoc]
  have hR : (Proj.basicOpenToSpec (cyclicGrading K H) (ofBaseGraded K H F) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F))).appTop =
      (Scheme.ΓSpecIso _).hom ≫
        CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F) ≫
        Proj.awayToSection (cyclicGrading K H) (ofBaseGraded K H F) ≫
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).topIso.inv := by
    rw [Scheme.Hom.comp_appTop,
        show (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F))).appTop =
          (Scheme.ΓSpecIso _).hom ≫
            CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F) ≫
            (Scheme.ΓSpecIso _).inv by
          rw [← Category.assoc, Iso.eq_comp_inv, Scheme.ΓSpecIso_naturality],
        Category.assoc, Category.assoc,
        show (Proj.basicOpenToSpec (cyclicGrading K H) (ofBaseGraded K H F)).appTop =
          (Proj.basicOpenToSpec (cyclicGrading K H) (ofBaseGraded K H F)).app ⊤ from rfl,
        Proj.basicOpenToSpec_app_top]
    simp only [Iso.inv_hom_id_assoc]
  rw [hL, hR] at happ
  have happ1 := (cancel_epi (Scheme.ΓSpecIso _).hom).mp happ
  have happ2 : Proj.awayToSection (P3Grad K) F ≫
        (piTK K H hH).appLE (Proj.basicOpen (P3Grad K) F)
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle =
      CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F) ≫
        Proj.awayToSection (cyclicGrading K H) (ofBaseGraded K H F) :=
    (cancel_mono (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).topIso.inv).mp
      (by simpa only [← Category.assoc] using happ1)
  exact congrArg (fun ψ => ψ.hom z) happ2

/-! ### Part 5d: Universal `CubicExt` Chart Iso on `D_+(x_i · G)` -/

end PiMorphisms

section SmoothCover16Proofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}

lemma smoothCover16T_isAffine (hS : SmoothSextic K H) (a : Fin 16) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    IsAffineOpen (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))
    ((ofBaseGraded K H).map_mem (w16Poly_mem hS.isHomog a)) (w16PolyDeg_pos a)

lemma smoothCover16T_covers (hS : SmoothSextic K H) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    (⨆ a : Fin 16, Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))) = ⊤ := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  have hcov : (piTK K H hS.isHomog).base x ∈ ⨆ a : Fin 16, Proj.basicOpen (P3Grad K) (w16Poly H a) := by
    rw [smoothCover16_covers hS]; trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hcov
  refine ⟨a, ?_⟩
  rw [← piTK_preimage_basicOpen K H hS.isHomog (w16PolyDeg_pos a) (w16Poly H a) (w16Poly_mem hS.isHomog a)]
  exact ha

/-- Pullback of `smoothCover16` to `CyclicThreefold K H hS.isHomog`: `π⁻¹ W_{i,j} = D_+(ofBase (w16Poly a))`. -/
abbrev smoothCover16T (hS : SmoothSextic K H) : FinAffineCover (CyclicThreefold K H hS.isHomog) :=
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  { m := 16
    open_ := fun a => Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))
    isAffine := smoothCover16T_isAffine hS
    covers := smoothCover16T_covers hS }

lemma openTH_eq_basicOpen (hH : H.IsHomogeneous 6) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    openTH hH = Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) :=
  piTK_preimage_basicOpen K H hH (by omega) H hH

lemma isAffineOpen_openTH (hH : H.IsHomogeneous 6) : IsAffineOpen (openTH hH) :=
  isAffineOpen_piTK_preimage_basicOpen K H hH (by omega) H hH

instance isAffine_openTH (hH : H.IsHomogeneous 6) : IsAffine (openTH hH).toScheme :=
  isAffineOpen_openTH hH

lemma smoothCover16TH_isAffine (hS : SmoothSextic K H) (a : Fin 16) :
    IsAffineOpen ((openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).open_ a) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  rw [← (openTH hS.isHomog).ι.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      openTH_eq_basicOpen hS.isHomog]
  change IsAffineOpen (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) ⊓
    Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a)))
  rw [← Proj.basicOpen_mul]
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) _
    (SetLike.mul_mem_graded ((ofBaseGraded K H).map_mem hS.isHomog)
      ((ofBaseGraded K H).map_mem (w16Poly_mem hS.isHomog a)))
    (by have := w16PolyDeg_pos a; omega)

lemma smoothCover16TH_covers (hS : SmoothSextic K H) :
    (⨆ a : Fin 16, (openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).open_ a) = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  have hx : (openTH hS.isHomog).ι.base x ∈ ⨆ a : Fin 16, (smoothCover16T hS).open_ a := by
    rw [smoothCover16T_covers hS]; trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
  exact ⟨a, ha⟩

lemma w16InterTail_mem (hH : H.IsHomogeneous 6) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    w16InterTail H α ∈ P3Grad K (w16InterTailDeg α) := by
  unfold w16InterTail w16InterTailDeg
  refine SetLike.mul_mem_graded (w16Factor_mem hH _) ?_
  have hprod : ∀ (s : Finset (Fin q)),
      ∏ k ∈ s, w16Poly H (α k.succ) ∈ P3Grad K (∑ k ∈ s, w16PolyDeg (α k.succ)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (SetLike.one_mem_graded (A := P3Grad K))
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact SetLike.mul_mem_graded (w16Poly_mem hH _) ih
  exact hprod Finset.univ

private lemma fin_iInf_succ {α : Type*} [CompleteLattice α] {n : ℕ} (U : Fin (n + 1 + 1) → α) :
    (⨅ k : Fin (n + 1 + 1), U k) = U 0 ⊓ ⨅ k : Fin (n + 1), U k.succ := by
  refine le_antisymm (le_inf (iInf_le U 0) (le_iInf fun k => iInf_le U k.succ)) ?_
  refine le_iInf fun k => Fin.cases inf_le_left (fun k' => inf_le_right.trans (iInf_le (fun j => U j.succ) k')) k

lemma smoothCover16_inter_eq (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16 hS).inter α =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α) := by
  have hprod_inter : ∀ {n : ℕ} (f : Fin (n + 1) → MvPolynomial (Fin 4) K),
      (⨅ k : Fin (n + 1), Proj.basicOpen (P3Grad K) (f k)) =
        Proj.basicOpen (P3Grad K) (∏ k : Fin (n + 1), f k) := by
    intro n
    induction n with
    | zero =>
      intro f
      simp
    | succ n' ih =>
      intro f
      rw [fin_iInf_succ, ih (fun k => f k.succ), ← Proj.basicOpen_mul, ← Fin.prod_univ_succ]
  change (⨅ k : Fin (q + 1), Proj.basicOpen (P3Grad K) (w16Poly H (α k))) = _
  rw [hprod_inter (fun k => w16Poly H (α k)), Fin.prod_univ_succ]
  simp only [w16Poly, w16InterTail, mul_assoc]

lemma smoothCover16T_inter_eq (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    (smoothCover16T hS).inter α =
      Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  have hpre_iInf : ∀ {n : ℕ} (U : Fin (n + 1) → (P3 K).Opens),
      piTK K H hS.isHomog ⁻¹ᵁ (⨅ k : Fin (n + 1), U k) = ⨅ k : Fin (n + 1), piTK K H hS.isHomog ⁻¹ᵁ U k := by
    intro n
    induction n with
    | zero => intro U; simp
    | succ n' ih =>
      intro U
      rw [fin_iInf_succ, fin_iInf_succ, ← ih (fun k => U k.succ)]
      rfl
  have h1 : (smoothCover16T hS).inter α = piTK K H hS.isHomog ⁻¹ᵁ (smoothCover16 hS).inter α := by
    change (⨅ k : Fin (q + 1), Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H (α k)))) =
      piTK K H hS.isHomog ⁻¹ᵁ (⨅ k : Fin (q + 1), Proj.basicOpen (P3Grad K) (w16Poly H (α k)))
    rw [hpre_iInf]
    refine iInf_congr fun k => ?_
    exact (piTK_preimage_basicOpen K H hS.isHomog (w16PolyDeg_pos (α k)) (w16Poly H (α k))
      (w16Poly_mem hS.isHomog (α k))).symm
  rw [h1, smoothCover16_inter_eq hS α,
      piTK_preimage_basicOpen K H hS.isHomog (by omega)
        (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)
        (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α))]

end SmoothCover16Proofs

end PiSchemeProofs

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.CyclicPiSchemeProp.{u} where
  piTK_comp_sP3 := @FptCyclicHomotopy.piTK_comp_sP3.{u}
  omegaTK_comp_piTK := @FptCyclicHomotopy.omegaTK_comp_piTK.{u}
  omegaTK_comp_sT := @FptCyclicHomotopy.omegaTK_comp_sT.{u}
  sigmaTK_comp_piTK := @FptCyclicHomotopy.sigmaTK_comp_piTK.{u}
  sigmaTK_comp_sT := @FptCyclicHomotopy.sigmaTK_comp_sT.{u}
  piTK_preimage_basicOpen := @FptCyclicHomotopy.piTK_preimage_basicOpen.{u}
  isAffineOpen_piTK_preimage_basicOpen := @FptCyclicHomotopy.isAffineOpen_piTK_preimage_basicOpen.{u}
  projBasicOpenSecEquiv_piTK := fun K _ _ H hH _d hd F hF _ _ z =>
    FptCyclicHomotopy.projBasicOpenSecEquiv_piTK K H hH hd F hF z
  smoothCover16T_isAffine := @FptCyclicHomotopy.smoothCover16T_isAffine.{u}
  smoothCover16T_covers := @FptCyclicHomotopy.smoothCover16T_covers.{u}
  smoothCover16TH_isAffine := @FptCyclicHomotopy.smoothCover16TH_isAffine.{u}
  smoothCover16TH_covers := @FptCyclicHomotopy.smoothCover16TH_covers.{u}
  w16InterTail_mem := @FptCyclicHomotopy.w16InterTail_mem.{u}
  smoothCover16_inter_eq := @FptCyclicHomotopy.smoothCover16_inter_eq.{u}
  smoothCover16T_inter_eq := @FptCyclicHomotopy.smoothCover16T_inter_eq.{u}

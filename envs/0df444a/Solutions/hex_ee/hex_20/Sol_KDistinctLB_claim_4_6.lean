-- Prove2me | solution 1 for KDistinctLB.claim_4_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:16:15.13513+00:00
-- url     : https://prove2.me/submissions/441979b9-1443-4767-ac62-dc79c5a94d02

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Theorems.hex_30.hex_76.Thm_KDistinctLB_proposition_4_5

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Classical

open KDistinctLB

namespace KD46

variable {n q : ℕ} [NeZero q]

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma app_eq_lin {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    app K v = Matrix.toEuclideanLin K v := rfl

lemma app_sum_smul {ι κ α : Type*} [Fintype ι] [Fintype α] (K : Matrix κ ι ℂ) (c : α → ℂ)
    (v : α → EuclideanSpace ℂ ι) : app K (∑ a, c a • v a) = ∑ a, c a • app K (v a) := by
  simp only [app_eq_lin, map_sum, map_smul]

lemma zeta_eq_std (a : ZMod q) : zeta q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma zeta_add (a b : ZMod q) : zeta q (a + b) = zeta q a * zeta q b := by
  simp only [zeta_eq_std, AddChar.map_add_eq_mul]

lemma norm_zeta (a : ZMod q) : ‖zeta q a‖ = 1 := by
  unfold zeta SelectiveDPT.rootPow
  have : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma star_zeta (a : ZMod q) : star (zeta q a) = zeta q (-a) := by
  have h1 : zeta q (-a) = (zeta q a)⁻¹ := by
    rw [zeta_eq_std, zeta_eq_std, AddChar.map_neg_eq_inv]
  rw [h1, Complex.inv_eq_conj (norm_zeta a)]
  rfl

lemma char_sum (σ : Inp n q) (hσ : σ ≠ 0) :
    ∑ x : Inp n q, zeta q (∑ i, σ i * x i) = 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i0, σ i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hσ (funext h)
  set e : Inp n q := Pi.single i0 1 with he
  have hge : zeta q (∑ i, σ i * e i) ≠ 1 := by
    have : ∑ i, σ i * e i = σ i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [he]
      · intro b _ hb
        simp [he, Pi.single_apply, hb]
      · simp
    rw [this, zeta_eq_std]
    intro h1
    apply hi0
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at h1
    exact ZMod.injective_stdAddChar h1
  have hshift : ∑ x : Inp n q, zeta q (∑ i, σ i * x i) =
      zeta q (∑ i, σ i * e i) * ∑ x : Inp n q, zeta q (∑ i, σ i * x i) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft e) _ _ (fun x => ?_)).symm
    simp only [Equiv.coe_addLeft, Pi.add_apply, mul_add, Finset.sum_add_distrib, zeta_add]
  have h1 : (1 - zeta q (∑ i, σ i * e i)) * ∑ x : Inp n q, zeta q (∑ i, σ i * x i) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hge
  · exact h

lemma card_inp : ((Fintype.card (Inp n q) : ℕ) : ℂ) = ((q : ℂ) ^ n) := by
  simp [Inp, Fintype.card_fun, ZMod.card]

lemma fourier_apply (σ : Inp n q) (y : Inp n q) :
    KDistinctLB.fourier σ y = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * zeta q (∑ k, σ k * y k) := rfl

/-- Orthonormality of the Fourier basis. -/
lemma fourier_inner (ρ σ : Inp n q) :
    ∑ x, star (KDistinctLB.fourier ρ x) * KDistinctLB.fourier σ x = if ρ = σ then 1 else 0 := by
  have hs : star (((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ)) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ x : Inp n q, star (KDistinctLB.fourier ρ x) * KDistinctLB.fourier σ x =
      (((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ)) *
        zeta q (∑ k, (σ - ρ) k * x k) := by
    intro x
    rw [fourier_apply, fourier_apply, star_mul', star_zeta, hs]
    have : zeta q (-∑ k, ρ k * x k) * zeta q (∑ k, σ k * x k) =
        zeta q (∑ k, (σ - ρ) k * x k) := by
      rw [← zeta_add]
      congr 1
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [← this]
    ring
  simp only [hterm, ← Finset.mul_sum]
  by_cases hρσ : ρ = σ
  · subst hρσ
    simp only [sub_self, Pi.zero_apply, zero_mul, Finset.sum_const_zero, if_true]
    have hz : zeta q 0 = 1 := by rw [zeta_eq_std, AddChar.map_zero_eq_one]
    simp only [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [card_inp]
    have hpos : (0 : ℝ) < (q : ℝ) ^ n := by
      have := NeZero.ne q
      positivity
    have hsq : ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ) * ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ) =
        (q : ℂ) ^ n := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      push_cast
      ring
    have hne : ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt ((q : ℝ) ^ n) := Real.sqrt_pos.mpr hpos
      exact_mod_cast this.ne'
    rw [← hsq]
    field_simp
  · rw [char_sum (σ - ρ) (sub_ne_zero.mpr (Ne.symm hρσ)), mul_zero, if_neg hρσ]

lemma fourierProj_fourier (𝓛 : Set (Finset (Fin n))) (σ : Inp n q) :
    app (fourierProj (q := q) 𝓛) (KDistinctLB.fourier σ) =
      if supp σ ∈ 𝓛 then KDistinctLB.fourier σ else 0 := by
  ext y
  rw [app_apply]
  unfold fourierProj
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ ρ : Inp n q, ∑ x, (if supp ρ ∈ 𝓛 then KDistinctLB.fourier ρ y *
      star (KDistinctLB.fourier ρ x) else 0) * KDistinctLB.fourier σ x =
      if supp ρ ∈ 𝓛 then KDistinctLB.fourier ρ y * (if ρ = σ then 1 else 0) else 0 := by
    intro ρ
    by_cases h1 : supp ρ ∈ 𝓛
    · simp only [if_pos h1]
      rw [← fourier_inner ρ σ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    · simp only [if_neg h1, zero_mul, Finset.sum_const_zero]
  simp only [h]
  rw [Finset.sum_eq_single σ]
  · by_cases hs : supp σ ∈ 𝓛 <;> simp [hs]
  · intro ρ _ hρ
    simp [hρ]
  · simp

lemma app_knowOpT {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) (μ : M)
    (v : EuclideanSpace ℂ (Inp n q)) :
    app (P.knowOpT L μ) v = app (P.UpsT μ) (app (fourierProj (q := q) (L μ)) v) := by
  ext j
  rw [app_apply, app_apply]
  show ∑ x, (∑ x', P.UpsT μ j x' * fourierProj (q := q) (L μ) x' x) * v x = _
  simp only [app_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

end KD46

open KD46 in
theorem solution {n q : ℕ} [NeZero q] {M R : Type*} [Fintype M] [Fintype R]
    (part : M → Setoid (Fin n)) (pM : M → ℝ) (correct : M → R → Prop) (μ : M)
    (hμ : 0 < pM μ) (α : Inp n q → ℂ) (L : M → Set (Finset (Fin n))) :
    app ((relaxedProblem (q := q) part pM correct).UpsT μ) (∑ σ, α σ • fourier σ) =
        ∑ τ : Quotient (part μ) → ZMod q,
          (∑ σ ∈ Sset (part μ) τ, α σ) • relaxedFourier part μ τ ∧
      app ((relaxedProblem (q := q) part pM correct).knowOpT L μ) (∑ σ, α σ • fourier σ) =
        ∑ τ : Quotient (part μ) → ZMod q,
          (∑ σ ∈ SsetL (part μ) (L μ) τ, α σ) • relaxedFourier part μ τ := by
  have h45 := fun σ => KDistinctLB.proposition_4_5 (q := q) part pM correct μ hμ σ
  refine ⟨?_, ?_⟩
  · rw [app_sum_smul]
    simp only [h45]
    simp only [Sset, Finset.sum_smul]
    have : ∀ τ : Quotient (part μ) → ZMod q,
        ∑ σ ∈ Finset.univ.filter (fun σ => tauOf (part μ) σ = τ), α σ • relaxedFourier part μ τ =
        ∑ σ ∈ Finset.univ.filter (fun σ => tauOf (part μ) σ = τ),
          α σ • relaxedFourier part μ (tauOf (part μ) σ) := by
      intro τ
      refine Finset.sum_congr rfl (fun σ hσ => ?_)
      rw [(Finset.mem_filter.mp hσ).2]
    simp only [this]
    rw [Finset.sum_fiberwise]
  · rw [app_knowOpT, app_sum_smul, app_sum_smul]
    simp only [fourierProj_fourier]
    have hif : ∀ σ : Inp n q, α σ • app ((relaxedProblem (q := q) part pM correct).UpsT μ)
        (if supp σ ∈ L μ then KDistinctLB.fourier σ else 0) =
        if supp σ ∈ L μ then α σ • relaxedFourier part μ (tauOf (part μ) σ) else 0 := by
      intro σ
      split_ifs
      · rw [h45]
      · simp [app]
    simp only [hif]
    simp only [SsetL, Finset.sum_smul]
    have : ∀ τ : Quotient (part μ) → ZMod q,
        ∑ σ ∈ Finset.univ.filter (fun σ => tauOf (part μ) σ = τ ∧ supp σ ∈ L μ),
          α σ • relaxedFourier part μ τ =
        ∑ σ ∈ Finset.univ.filter (fun σ => tauOf (part μ) σ = τ),
          if supp σ ∈ L μ then α σ • relaxedFourier part μ (tauOf (part μ) σ) else 0 := by
      intro τ
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun σ => tauOf (part μ) σ = τ)) (fun σ => supp σ ∈ L μ)]
      rw [Finset.filter_filter]
      have h2 : ∑ σ ∈ (Finset.univ.filter (fun σ => tauOf (part μ) σ = τ)).filter
          (fun σ => ¬ supp σ ∈ L μ),
          (if supp σ ∈ L μ then α σ • relaxedFourier part μ (tauOf (part μ) σ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun σ hσ => ?_)
        rw [if_neg (Finset.mem_filter.mp hσ).2]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl (fun σ hσ => ?_)
      obtain ⟨h1, h3⟩ := (Finset.mem_filter.mp hσ).2
      rw [if_pos h3, h1]
    simp only [this]
    rw [Finset.sum_fiberwise]

-- Prove2me | solution 1 for PrivAmpRenyi.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @mischa-thisness
-- created : 2026-12-16T08:25:33.284714+00:00
-- url     : https://prove2.me/submissions/b0cf87b3-234a-40ba-973a-61871ee16b62

import Definitions.hex_15.hex_9e.Def_PrivAmpRenyi_Randomizing
import Definitions.hex_7e.hex_ae.Def_PrivAmpRenyi_TwoUniversal

open Matrix
open scoped ComplexOrder ENNReal

namespace SolLemma6

lemma schattenNorm_two_eq_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    WHMultiplicativity.schattenNorm 2 X = Real.sqrt (Xᴴ * X).trace.re := by
  unfold WHMultiplicativity.schattenNorm
  rw [if_neg (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [h2]
  have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hdiv]
  have hfun : (fun x : ℝ => x ^ (1 : ℝ)) = id := funext Real.rpow_one
  rw [hfun]
  have hsa : IsSelfAdjoint (Xᴴ * X) := by
    rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [cfc_id ℝ (Xᴴ * X), Real.sqrt_eq_rpow]

lemma trace_conjTranspose_mul_re_eq_sum_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) :
    (Xᴴ * X).trace.re = ∑ i : ι, ∑ j : ι, ‖X i j‖ ^ 2 := by
  have htr : (Xᴴ * X).trace = ∑ i : ι, ∑ j : ι, ((‖X i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [htr]
  simp only [Complex.re_sum, Complex.ofReal_re]

lemma trace_conjTranspose_mul_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) :
    0 ≤ (Xᴴ * X).trace.re := by
  rw [trace_conjTranspose_mul_re_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma schattenNorm_two_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    WHMultiplicativity.schattenNorm 2 X ^ 2 = ∑ i : ι, ∑ j : ι, ‖X i j‖ ^ 2 := by
  rw [schattenNorm_two_eq_sqrt, Real.sq_sqrt (trace_conjTranspose_mul_re_nonneg X),
    trace_conjTranspose_mul_re_eq_sum_norm_sq]

lemma schattenNorm_two_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    0 ≤ WHMultiplicativity.schattenNorm 2 X := by
  rw [schattenNorm_two_eq_sqrt]
  exact Real.sqrt_nonneg _

lemma pmf_toReal_summable {H : Type*} (p : PMF H) : Summable (fun h => (p h).toReal) := by
  have hne : ∑' h, p h ≠ ⊤ := by rw [p.tsum_coe]; exact ENNReal.one_ne_top
  exact ENNReal.summable_toReal hne

lemma pmf_toReal_tsum {H : Type*} (p : PMF H) : ∑' h, (p h).toReal = 1 := by
  have hne : ∀ h, p h ≠ ⊤ := fun h => p.apply_ne_top h
  rw [← ENNReal.tsum_toReal_eq hne, p.tsum_coe, ENNReal.toReal_one]

lemma pmf_indicator_tsum {H : Type*} (p : PMF H) (S : Set H) [DecidablePred (· ∈ S)] :
    ∑' h, (p h).toReal * (if h ∈ S then (1 : ℝ) else 0) = (p.toOuterMeasure S).toReal := by
  have h1 : ∀ h : H, (p h).toReal * (if h ∈ S then (1 : ℝ) else 0) =
      (S.indicator p h).toReal := by
    intro h
    by_cases hs : h ∈ S <;> simp [Set.indicator, hs]
  simp_rw [h1]
  have hne : ∀ h : H, S.indicator p h ≠ ⊤ := by
    intro h
    by_cases hs : h ∈ S
    · simp [Set.indicator, hs, p.apply_ne_top h]
    · simp [Set.indicator, hs]
  rw [← ENNReal.tsum_toReal_eq hne, ← PMF.toOuterMeasure_apply]

lemma hashDiff_apply {A C E : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (f : A → C) (X : Matrix (A × E) (A × E) ℂ)
    (c₁ c₂ : C) (e₁ e₂ : E) :
    PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X
      (c₁, e₁) (c₂, e₂) =
      if c₁ = c₂ then
        (∑ a ∈ Finset.univ.filter (fun a => f a = c₁), X (a, e₁) (a, e₂)) -
          ((Fintype.card C : ℂ))⁻¹ * (∑ a : A, X (a, e₁) (a, e₂))
      else 0 := by
  change (PrivAmpRenyi.hashChannel f (fun a a' => X (a, e₁) (a', e₂)) -
      PrivAmpRenyi.unifChannel A C (fun a a' => X (a, e₁) (a', e₂))) c₁ c₂ = _
  rw [Matrix.sub_apply]
  have hunif : PrivAmpRenyi.unifChannel A C (fun a a' => X (a, e₁) (a', e₂)) c₁ c₂ =
      if c₁ = c₂ then ((Fintype.card C : ℂ))⁻¹ * ∑ a : A, X (a, e₁) (a, e₂) else 0 := by
    change (Matrix.trace (fun a a' => X (a, e₁) (a', e₂)) •
        (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))) c₁ c₂ = _
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace, Matrix.diag]
    split_ifs <;> ring
  have hhash : PrivAmpRenyi.hashChannel f (fun a a' => X (a, e₁) (a', e₂)) c₁ c₂ =
      if c₁ = c₂ then ∑ a ∈ Finset.univ.filter (fun a => f a = c₁), X (a, e₁) (a, e₂) else 0 := by
    simp only [PrivAmpRenyi.hashChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [ite_true]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hfa : f a = c₁ <;> simp [hfa]
    · simp only [hc, ite_false]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : f a = c₁
      · simp [h1, hc]
      · simp [h1]
  rw [hhash, hunif]
  split_ifs <;> simp

lemma sum_fiber_sub_avg_norm_sq {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (hC : 0 < Fintype.card C) (f : A → C) (v : A → ℂ) :
    ∑ c : C, ‖(∑ a ∈ Finset.univ.filter (fun a => f a = c), v a) -
        ((Fintype.card C : ℂ))⁻¹ * (∑ a : A, v a)‖ ^ 2 =
      ∑ a₁ : A, ∑ a₂ : A,
        ((if f a₁ = f a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
          (star (v a₁) * v a₂).re := by
  set S : ℂ := ∑ a : A, v a
  set B : C → ℂ := fun c => ∑ a ∈ Finset.univ.filter (fun a => f a = c), v a
  have hsumB : ∑ c : C, B c = S := by
    simpa [B, S] using Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (f := v) (fun _ _ => Finset.mem_univ _)
  have hCpos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr hC
  have hCne : (Fintype.card C : ℝ) ≠ 0 := hCpos.ne'
  have hCneC : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast hCne
  have hexp : ∀ c : C, ‖B c - ((Fintype.card C : ℂ))⁻¹ * S‖ ^ 2 =
      ‖B c‖ ^ 2 - 2 * (Fintype.card C : ℝ)⁻¹ * (star (B c) * S).re +
        ((Fintype.card C : ℝ)⁻¹) ^ 2 * ‖S‖ ^ 2 := by
    intro c
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have h1 : (‖B c - ((Fintype.card C : ℂ))⁻¹ * S‖ ^ 2 : ℝ) =
        (star (B c - ((Fintype.card C : ℂ))⁻¹ * S) * (B c - ((Fintype.card C : ℂ))⁻¹ * S)).re := by
      rw [← hnorm, Complex.ofReal_re]
    rw [h1]
    have hstarC : star ((Fintype.card C : ℂ))⁻¹ = ((Fintype.card C : ℂ))⁻¹ := by
      simp [Complex.star_def]
    have hmul : star (B c - ((Fintype.card C : ℂ))⁻¹ * S) * (B c - ((Fintype.card C : ℂ))⁻¹ * S) =
        star (B c) * B c - ((Fintype.card C : ℂ))⁻¹ * (star (B c) * S + star S * B c) +
          (((Fintype.card C : ℂ))⁻¹) ^ 2 * (star S * S) := by
      rw [star_sub, star_mul', hstarC]
      ring
    rw [hmul]
    have hsym : (star (B c) * S + star S * B c).re = 2 * (star (B c) * S).re := by
      have hconj : star S * B c = star (star (B c) * S) := by simp [mul_comm]
      rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    have hinvC : ((Fintype.card C : ℂ))⁻¹ = (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp [Complex.ofReal_inv]
    rw [← hnorm (B c), ← hnorm S, hinvC, ← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hsym]
    ring
  have hLHS : ∑ c : C, ‖B c - ((Fintype.card C : ℂ))⁻¹ * S‖ ^ 2 =
      (∑ c : C, ‖B c‖ ^ 2) - (Fintype.card C : ℝ)⁻¹ * ‖S‖ ^ 2 := by
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hmid : ∑ c : C, 2 * (Fintype.card C : ℝ)⁻¹ * (star (B c) * S).re =
        2 * (Fintype.card C : ℝ)⁻¹ * ‖S‖ ^ 2 := by
      rw [← Finset.mul_sum]
      have hs : ∑ c : C, (star (B c) * S).re = ‖S‖ ^ 2 := by
        have hsum_star : ∑ c : C, star (B c) * S = star S * S := by
          rw [← Finset.sum_mul, ← star_sum, hsumB]
        rw [← Complex.re_sum, hsum_star, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hs]
    rw [hmid]
    field_simp [hCne]
    ring
  rw [hLHS]
  have hBsq : ∑ c : C, ‖B c‖ ^ 2 =
      ∑ a₁ : A, ∑ a₂ : A, (if f a₁ = f a₂ then (1 : ℝ) else 0) * (star (v a₁) * v a₂).re := by
    have h1 : ∀ c : C, ‖B c‖ ^ 2 =
        ∑ a₁ ∈ Finset.univ.filter (fun a => f a = c),
          ∑ a₂ ∈ Finset.univ.filter (fun a => f a = c), (star (v a₁) * v a₂).re := by
      intro c
      have hn : ((‖B c‖ ^ 2 : ℝ) : ℂ) = star (B c) * B c := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hre : ‖B c‖ ^ 2 = (star (B c) * B c).re := by rw [← hn, Complex.ofReal_re]
      rw [hre]
      simp only [B, star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
    simp_rw [h1]
    have h2 : ∀ c : C,
        ∑ a₁ ∈ Finset.univ.filter (fun a => f a = c),
          ∑ a₂ ∈ Finset.univ.filter (fun a => f a = c), (star (v a₁) * v a₂).re =
        ∑ a₁ : A, ∑ a₂ : A,
          if f a₁ = c ∧ f a₂ = c then (star (v a₁) * v a₂).re else 0 := by
      intro c
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      by_cases h1c : f a₁ = c
      · simp [h1c, Finset.sum_filter]
      · simp [h1c]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    by_cases h12 : f a₁ = f a₂
    · rw [Finset.sum_eq_single (f a₁)]
      · simp [h12]
      · intro c _ hc
        simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h12, ite_false, zero_mul]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hnot : ¬ (f a₁ = c ∧ f a₂ = c) := fun ⟨h1c, h2c⟩ => h12 (h1c.trans h2c.symm)
      simp [hnot]
  have hSsq : (Fintype.card C : ℝ)⁻¹ * ‖S‖ ^ 2 =
      ∑ a₁ : A, ∑ a₂ : A, (Fintype.card C : ℝ)⁻¹ * (star (v a₁) * v a₂).re := by
    have hn : ((‖S‖ ^ 2 : ℝ) : ℂ) = star S * S := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hre : ‖S‖ ^ 2 = ∑ a₁ : A, ∑ a₂ : A, (star (v a₁) * v a₂).re := by
      rw [← Complex.ofReal_re (‖S‖ ^ 2), hn]
      simp only [S, star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
    rw [hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
  rw [hBsq, hSsq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  ring

lemma schattenNorm_two_hashDiff_sq_le_bound {A C E : Type} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    (hC : 0 < Fintype.card C) (f : A → C) (X : Matrix (A × E) (A × E) ℂ) :
    WHMultiplicativity.schattenNorm 2
      (PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X) ^ 2 ≤
      ∑ e₁ : E, ∑ e₂ : E, ∑ a₁ : A, ∑ a₂ : A,
        (1 + (Fintype.card C : ℝ)⁻¹) * |(star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re| := by
  rw [schattenNorm_two_sq]
  simp only [Fintype.sum_prod_type]
  have hrow : ∀ e₁ e₂ : E,
      ∑ c₁ : C, ∑ c₂ : C,
        ‖PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X
          (c₁, e₁) (c₂, e₂)‖ ^ 2 =
      ∑ a₁ : A, ∑ a₂ : A,
        ((if f a₁ = f a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
          (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re := by
    intro e₁ e₂
    have hdiag : ∀ c₁ : C,
        ∑ c₂ : C,
          ‖PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X
            (c₁, e₁) (c₂, e₂)‖ ^ 2 =
        ‖(∑ a ∈ Finset.univ.filter (fun a => f a = c₁), X (a, e₁) (a, e₂)) -
          ((Fintype.card C : ℂ))⁻¹ * (∑ a : A, X (a, e₁) (a, e₂))‖ ^ 2 := by
      intro c₁
      rw [Finset.sum_eq_single c₁]
      · rw [hashDiff_apply]; simp
      · intro c₂ _ hc2; rw [hashDiff_apply]; simp [Ne.symm hc2]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag]
    exact sum_fiber_sub_avg_norm_sq hC f (fun a => X (a, e₁) (a, e₂))
  have hreord : ∑ c₁ : C, ∑ e₁ : E, ∑ c₂ : C, ∑ e₂ : E,
      ‖PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X
        (c₁, e₁) (c₂, e₂)‖ ^ 2 =
      ∑ e₁ : E, ∑ e₂ : E, ∑ c₁ : C, ∑ c₂ : C,
        ‖PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X
          (c₁, e₁) (c₂, e₂)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    trans ∑ c₁ : C, ∑ e₂ : E, ∑ c₂ : C,
      ‖PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X
        (c₁, e₁) (c₂, e₂)‖ ^ 2
    · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hreord]
  simp_rw [hrow]
  refine Finset.sum_le_sum fun e₁ _ => Finset.sum_le_sum fun e₂ _ =>
    Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ => ?_
  have h1 : |(if f a₁ = f a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹| ≤
      1 + (Fintype.card C : ℝ)⁻¹ := by
    have hinv : 0 ≤ (Fintype.card C : ℝ)⁻¹ := by positivity
    by_cases h : f a₁ = f a₂
    · simp only [h, ite_true]
      exact (abs_sub _ _).trans (by rw [abs_one, abs_of_nonneg hinv])
    · simp only [h, ite_false, zero_sub, abs_neg, abs_of_nonneg hinv]
      linarith
  calc ((if f a₁ = f a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
        (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re
      ≤ |((if f a₁ = f a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
          (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re| := le_abs_self _
    _ = |(if f a₁ = f a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹| *
          |(star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re| := abs_mul _ _
    _ ≤ (1 + (Fintype.card C : ℝ)⁻¹) *
          |(star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

lemma schattenNorm_two_hashDiff_sq_eq {A C E : Type} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    (hC : 0 < Fintype.card C) (f : A → C) (X : Matrix (A × E) (A × E) ℂ) :
    WHMultiplicativity.schattenNorm 2
      (PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X) ^ 2 =
      ∑ e₁ : E, ∑ e₂ : E, ∑ a₁ : A, ∑ a₂ : A,
        ((if f a₁ = f a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
          (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re := by
  rw [schattenNorm_two_sq]
  simp only [Fintype.sum_prod_type]
  have hreord : ∑ c₁ : C, ∑ e₁ : E, ∑ c₂ : C, ∑ e₂ : E,
      ‖PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X
        (c₁, e₁) (c₂, e₂)‖ ^ 2 =
      ∑ e₁ : E, ∑ e₂ : E, ∑ c₁ : C, ∑ c₂ : C,
        ‖PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X
          (c₁, e₁) (c₂, e₂)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    trans ∑ c₁ : C, ∑ e₂ : E, ∑ c₂ : C,
      ‖PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X
        (c₁, e₁) (c₂, e₂)‖ ^ 2
    · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hreord]
  refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
  have hdiag : ∀ c₁ : C,
      ∑ c₂ : C,
        ‖PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel f - PrivAmpRenyi.unifChannel A C) X
          (c₁, e₁) (c₂, e₂)‖ ^ 2 =
      ‖(∑ a ∈ Finset.univ.filter (fun a => f a = c₁), X (a, e₁) (a, e₂)) -
        ((Fintype.card C : ℂ))⁻¹ * (∑ a : A, X (a, e₁) (a, e₂))‖ ^ 2 := by
    intro c₁
    rw [Finset.sum_eq_single c₁]
    · rw [hashDiff_apply]; simp
    · intro c₂ _ hc2; rw [hashDiff_apply]; simp [Ne.symm hc2]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hdiag]
  exact sum_fiber_sub_avg_norm_sq hC f (fun a => X (a, e₁) (a, e₂))

end SolLemma6

theorem solution {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    {H : Type*} (p : PMF H) (hash : H → A → C) (h2 : PrivAmpRenyi.IsTwoUniversal p hash) :
    ∀ (E : Type) [Fintype E] [DecidableEq E], PrivAmpRenyi.IsRandomizingCQ E p hash 1 := by
  intro E _ _ X hCQ
  simp only [one_mul]
  by_cases hC0 : Fintype.card C = 0
  · haveI : IsEmpty C := Fintype.card_eq_zero_iff.mp hC0
    have hzero : ∀ h : H, WHMultiplicativity.schattenNorm 2
        (PrivAmpRenyi.tensorId
          (PrivAmpRenyi.hashChannel (hash h) - PrivAmpRenyi.unifChannel A C) X) = 0 := by
      intro h
      rw [SolLemma6.schattenNorm_two_eq_sqrt, SolLemma6.trace_conjTranspose_mul_re_eq_sum_norm_sq]
      simp
    simp [hzero]
  have hC : 0 < Fintype.card C := Nat.pos_of_ne_zero hC0
  set Y : H → Matrix (C × E) (C × E) ℂ := fun h =>
    PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel (hash h) - PrivAmpRenyi.unifChannel A C) X
  set M : ℝ := WHMultiplicativity.schattenNorm 2 X
  have hMnn : 0 ≤ M := SolLemma6.schattenNorm_two_nonneg X
  by_cases hM0 : M = 0
  · have hX0 : X = 0 := by
      have hsq : ∑ i : A × E, ∑ j : A × E, ‖X i j‖ ^ 2 = 0 := by
        rw [← SolLemma6.schattenNorm_two_sq]
        change M ^ 2 = 0
        rw [hM0]; norm_num
      ext i j
      have hi : ∑ j' : A × E, ‖X i j'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
          hsq i (Finset.mem_univ i)
      have hij : ‖X i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
      have hnorm0 : ‖X i j‖ = 0 := sq_eq_zero_iff.mp hij
      exact norm_eq_zero.mp hnorm0
    have hY0 : ∀ h : H, WHMultiplicativity.schattenNorm 2 (Y h) = 0 := by
      intro h
      have hYeq : Y h = 0 := by
        ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
        change PrivAmpRenyi.tensorId
            (PrivAmpRenyi.hashChannel (hash h) - PrivAmpRenyi.unifChannel A C) X (c₁, e₁) (c₂, e₂) = 0
        rw [SolLemma6.hashDiff_apply, hX0]
        simp
      rw [hYeq, SolLemma6.schattenNorm_two_eq_sqrt]
      simp
    have hY0' : ∀ h : H, WHMultiplicativity.schattenNorm 2
        (PrivAmpRenyi.tensorId
          (PrivAmpRenyi.hashChannel (hash h) - PrivAmpRenyi.unifChannel A C) X) = 0 := hY0
    simp [hY0']
  have hMpos : 0 < M := lt_of_le_of_ne hMnn (Ne.symm hM0)
  set B : ℝ := ∑ e₁ : E, ∑ e₂ : E, ∑ a₁ : A, ∑ a₂ : A,
    (1 + (Fintype.card C : ℝ)⁻¹) * |(star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re|
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (abs_nonneg _)
  have hYsq_le_B : ∀ h : H, WHMultiplicativity.schattenNorm 2 (Y h) ^ 2 ≤ B :=
    fun h => SolLemma6.schattenNorm_two_hashDiff_sq_le_bound hC (hash h) X
  have hY_le_sqrtB : ∀ h : H, WHMultiplicativity.schattenNorm 2 (Y h) ≤ Real.sqrt B := by
    intro h
    calc WHMultiplicativity.schattenNorm 2 (Y h)
        = Real.sqrt (WHMultiplicativity.schattenNorm 2 (Y h) ^ 2) :=
          (Real.sqrt_sq (SolLemma6.schattenNorm_two_nonneg (Y h))).symm
      _ ≤ Real.sqrt B := Real.sqrt_le_sqrt (hYsq_le_B h)
  have hpsumm : Summable (fun h => (p h).toReal) := SolLemma6.pmf_toReal_summable p
  have hsumm_Ysq : Summable (fun h => (p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun h => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (fun h => mul_le_mul_of_nonneg_left (hYsq_le_B h) ENNReal.toReal_nonneg)
      (hpsumm.mul_right B)
  have hsumm_Y : Summable (fun h => (p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h)) :=
    Summable.of_nonneg_of_le
      (fun h => mul_nonneg ENNReal.toReal_nonneg (SolLemma6.schattenNorm_two_nonneg (Y h)))
      (fun h => mul_le_mul_of_nonneg_left (hY_le_sqrtB h) ENNReal.toReal_nonneg)
      (hpsumm.mul_right (Real.sqrt B))
  have hterm_summ : ∀ (e₁ e₂ : E) (a₁ a₂ : A),
      Summable (fun h : H => (p h).toReal *
        (((if hash h a₁ = hash h a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
          (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re)) := by
    intro e₁ e₂ a₁ a₂
    set K : ℝ := (1 + (Fintype.card C : ℝ)⁻¹) *
      |(star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re|
    refine Summable.of_norm_bounded (hpsumm.mul_right K) fun h => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hinv : 0 ≤ (Fintype.card C : ℝ)⁻¹ := by positivity
    by_cases h12 : hash h a₁ = hash h a₂
    · simp only [h12, ite_true]
      exact (abs_sub _ _).trans (by rw [abs_one, abs_of_nonneg hinv])
    · simp only [h12, ite_false, zero_sub, abs_neg, abs_of_nonneg hinv]
      linarith
  have htsum_sq : ∑' h : H, (p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h) ^ 2 ≤ M ^ 2 := by
    have hrew : (fun h : H => (p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h) ^ 2) =
        fun h : H => ∑ e₁ : E, ∑ e₂ : E, ∑ a₁ : A, ∑ a₂ : A,
          (p h).toReal *
            (((if hash h a₁ = hash h a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
              (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re) := by
      funext h
      rw [SolLemma6.schattenNorm_two_hashDiff_sq_eq hC (hash h) X]
      simp only [Finset.mul_sum]
    rw [hrew]
    rw [Summable.tsum_finsetSum (fun e₁ _ =>
      summable_sum fun e₂ _ => summable_sum fun a₁ _ =>
        summable_sum fun a₂ _ => hterm_summ e₁ e₂ a₁ a₂)]
    have hcomm : ∑ e₁ : E, ∑' h : H, ∑ e₂ : E, ∑ a₁ : A, ∑ a₂ : A,
          (p h).toReal *
            (((if hash h a₁ = hash h a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
              (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re) =
        ∑ e₁ : E, ∑ e₂ : E, ∑ a₁ : A, ∑ a₂ : A,
          ∑' h : H, (p h).toReal *
            (((if hash h a₁ = hash h a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
              (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re) := by
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Summable.tsum_finsetSum (fun e₂ _ =>
        summable_sum fun a₁ _ => summable_sum fun a₂ _ => hterm_summ e₁ e₂ a₁ a₂)]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [Summable.tsum_finsetSum (fun a₁ _ =>
        summable_sum fun a₂ _ => hterm_summ e₁ e₂ a₁ a₂)]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Summable.tsum_finsetSum (fun a₂ _ => hterm_summ e₁ e₂ a₁ a₂)]
    rw [hcomm]
    have hinner : ∀ (e₁ e₂ : E) (a₁ a₂ : A),
        ∑' h : H, (p h).toReal *
          (((if hash h a₁ = hash h a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
            (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re) =
        if a₁ = a₂ then (1 - (Fintype.card C : ℝ)⁻¹) * ‖X (a₁, e₁) (a₁, e₂)‖ ^ 2 else 0 := by
      intro e₁ e₂ a₁ a₂
      have hfactor : ∀ h : H,
          (p h).toReal *
            (((if hash h a₁ = hash h a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
              (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re) =
          ((p h).toReal * ((if hash h a₁ = hash h a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹)) *
            (star (X (a₁, e₁) (a₁, e₂)) * X (a₂, e₁) (a₂, e₂)).re := fun h => by ring
      simp_rw [hfactor, tsum_mul_right]
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [ite_true]
        have hconst : (fun h : H => (p h).toReal * (1 - (Fintype.card C : ℝ)⁻¹)) =
            fun h : H => (p h).toReal * (1 - (Fintype.card C : ℝ)⁻¹) := rfl
        rw [tsum_mul_right, SolLemma6.pmf_toReal_tsum, one_mul]
        have hnsq : (star (X (a₁, e₁) (a₁, e₂)) * X (a₁, e₁) (a₁, e₂)).re =
            ‖X (a₁, e₁) (a₁, e₂)‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hnsq]
      · simp only [ha, ite_false]
        have hsplit : (fun h : H => (p h).toReal *
              ((if hash h a₁ = hash h a₂ then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹)) =
            fun h : H => (p h).toReal * (if hash h a₁ = hash h a₂ then (1 : ℝ) else 0) -
              (p h).toReal * (Fintype.card C : ℝ)⁻¹ := by
          funext h; ring
        rw [hsplit]
        have hs1 : Summable (fun h : H =>
            (p h).toReal * (if hash h a₁ = hash h a₂ then (1 : ℝ) else 0)) :=
          Summable.of_nonneg_of_le
            (fun h => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
            (fun h => mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
            hpsumm
        have hs2 : Summable (fun h : H => (p h).toReal * (Fintype.card C : ℝ)⁻¹) :=
          hpsumm.mul_right _
        rw [hs1.tsum_sub hs2, tsum_mul_right, SolLemma6.pmf_toReal_tsum, one_mul]
        have hind : ∑' h : H, (p h).toReal * (if hash h a₁ = hash h a₂ then (1 : ℝ) else 0) =
            (p.toOuterMeasure {h : H | hash h a₁ = hash h a₂}).toReal := by
          letI : DecidablePred (· ∈ ({h : H | hash h a₁ = hash h a₂} : Set H)) :=
            fun h => inferInstanceAs (Decidable (hash h a₁ = hash h a₂))
          exact SolLemma6.pmf_indicator_tsum p {h : H | hash h a₁ = hash h a₂}
        rw [hind, h2 a₁ a₂ ha, ENNReal.toReal_inv, ENNReal.toReal_natCast, sub_self, zero_mul]
    simp_rw [hinner]
    have hdiag_sum : ∑ e₁ : E, ∑ e₂ : E, ∑ a₁ : A, ∑ a₂ : A,
        (if a₁ = a₂ then (1 - (Fintype.card C : ℝ)⁻¹) * ‖X (a₁, e₁) (a₁, e₂)‖ ^ 2 else 0) =
        (1 - (Fintype.card C : ℝ)⁻¹) * ∑ e₁ : E, ∑ e₂ : E, ∑ a : A, ‖X (a, e₁) (a, e₂)‖ ^ 2 := by
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    rw [hdiag_sum]
    have hMsq : M ^ 2 = ∑ e₁ : E, ∑ e₂ : E, ∑ a : A, ‖X (a, e₁) (a, e₂)‖ ^ 2 := by
      rw [SolLemma6.schattenNorm_two_sq]
      simp only [Fintype.sum_prod_type]
      have hcq_zero : ∀ (a₁ : A) (e₁ : E) (a₂ : A) (e₂ : E),
          a₁ ≠ a₂ → ‖X (a₁, e₁) (a₂, e₂)‖ ^ 2 = 0 := by
        intro a₁ e₁ a₂ e₂ hne
        rw [hCQ a₁ a₂ e₁ e₂ hne]; simp
      have hinner_a : ∀ (a₁ : A) (e₁ : E),
          ∑ a₂ : A, ∑ e₂ : E, ‖X (a₁, e₁) (a₂, e₂)‖ ^ 2 =
            ∑ e₂ : E, ‖X (a₁, e₁) (a₁, e₂)‖ ^ 2 := by
        intro a₁ e₁
        rw [Finset.sum_eq_single a₁]
        · intro a₂ _ hne
          exact Finset.sum_eq_zero fun e₂ _ => hcq_zero a₁ e₁ a₂ e₂ (Ne.symm hne)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner_a]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm
    rw [← hMsq]
    have hle1 : 1 - (Fintype.card C : ℝ)⁻¹ ≤ 1 := by
      have : 0 ≤ (Fintype.card C : ℝ)⁻¹ := by positivity
      linarith
    exact mul_le_of_le_one_left (sq_nonneg M) hle1
  have htsum_real : ∑' h : H, (p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h) ≤ M := by
    have hamgm : ∀ h : H,
        (p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h) ≤
          (2 * M)⁻¹ * ((p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h) ^ 2) +
          (M / 2) * (p h).toReal := by
      intro h
      have hsq_nn : 0 ≤ (WHMultiplicativity.schattenNorm 2 (Y h) - M) ^ 2 := sq_nonneg _
      have h1 : WHMultiplicativity.schattenNorm 2 (Y h) ≤
          (2 * M)⁻¹ * WHMultiplicativity.schattenNorm 2 (Y h) ^ 2 + M / 2 := by
        have hM2 : 0 < 2 * M := by linarith
        rw [inv_mul_eq_div]
        have hstep : 2 * M * WHMultiplicativity.schattenNorm 2 (Y h) ≤
            WHMultiplicativity.schattenNorm 2 (Y h) ^ 2 + M ^ 2 := by nlinarith
        have hdiv : WHMultiplicativity.schattenNorm 2 (Y h) ≤
            (WHMultiplicativity.schattenNorm 2 (Y h) ^ 2 + M ^ 2) / (2 * M) := by
          rw [le_div_iff₀ hM2]
          linarith
        have hsimp : (WHMultiplicativity.schattenNorm 2 (Y h) ^ 2 + M ^ 2) / (2 * M) =
            WHMultiplicativity.schattenNorm 2 (Y h) ^ 2 / (2 * M) + M / 2 := by
          field_simp [hMpos.ne']
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := p h))
      linarith
    have hsum_rhs : Summable (fun h : H =>
        (2 * M)⁻¹ * ((p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h) ^ 2) +
        (M / 2) * (p h).toReal) :=
      (hsumm_Ysq.mul_left _).add (hpsumm.mul_left _)
    calc ∑' h : H, (p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h)
        ≤ ∑' h : H, ((2 * M)⁻¹ * ((p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h) ^ 2) +
            (M / 2) * (p h).toReal) := hsumm_Y.tsum_le_tsum hamgm hsum_rhs
      _ = (2 * M)⁻¹ * (∑' h : H, (p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h) ^ 2) +
          (M / 2) * (∑' h : H, (p h).toReal) := by
            rw [(hsumm_Ysq.mul_left _).tsum_add (hpsumm.mul_left _), tsum_mul_left, tsum_mul_left]
      _ ≤ (2 * M)⁻¹ * M ^ 2 + (M / 2) * 1 := by
            rw [SolLemma6.pmf_toReal_tsum]
            gcongr
      _ = M := by field_simp [hMpos.ne']; ring
  have hlhs_eq : ∑' h : H, p h * ENNReal.ofReal (WHMultiplicativity.schattenNorm 2 (Y h)) =
      ENNReal.ofReal (∑' h : H, (p h).toReal * WHMultiplicativity.schattenNorm 2 (Y h)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun h => mul_nonneg ENNReal.toReal_nonneg (SolLemma6.schattenNorm_two_nonneg (Y h)))
      hsumm_Y]
    refine tsum_congr fun h => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top h)]
  rw [hlhs_eq]
  exact ENNReal.ofReal_le_ofReal htsum_real

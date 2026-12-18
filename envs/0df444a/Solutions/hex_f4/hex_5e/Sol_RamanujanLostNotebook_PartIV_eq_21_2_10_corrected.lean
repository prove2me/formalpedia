-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.eq_21_2_10_corrected
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T05:40:15.212861+00:00
-- url     : https://prove2.me/submissions/cb1af849-c154-4040-8539-d56d2bf7bbe1

import Mathlib

noncomputable section
open Filter Topology MeasureTheory Set Real
open scoped FourierTransform SchwartzMap

namespace LR

private def χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma chi_val (n : ℕ) : χ n = (ZMod.χ₄ n : ℤ) := rfl

private lemma chi_ne : χ ≠ 1 := by
  intro h
  have e := chi_val 3
  rw [h, MulChar.one_apply (by decide), ZMod.χ₄_nat_three_mod_four (by decide)] at e
  norm_num at e

private def oddTerm (x : ℝ) (k : ℕ) := 1 / (2 * (k : ℝ) + 1) ^ x

private lemma beta_series {x : ℝ} (hx : 1 < x) :
    χ.LFunction x = ((∑' k, (-1 : ℝ) ^ k * oddTerm x k : ℝ) : ℂ) := by
  have hs : Summable (oddTerm x) := by
    unfold oddTerm
    simpa [Function.comp_def] using (Real.summable_one_div_nat_rpow.mpr hx).comp_injective
      (show Function.Injective (fun n : ℕ ↦ 2 * n + 1) by intro i j e; dsimp at e; omega)
  rw [χ.LFunction_eq_LSeries (by simpa), LSeries]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
  apply HasSum.tsum_eq
  rw [← zero_add ((↑(∑' k, (-1 : ℝ) ^ k * oddTerm x k)) : ℂ)]
  apply HasSum.even_add_odd
  · convert! (hasSum_zero (α := ℂ) (β := ℕ)) using 1
    funext n
    rw [LSeries.term_of_ne_zero' hx0, chi_val, ZMod.χ₄_nat_eq_if_mod_four, if_pos (by omega)]
    simp
  · refine (Complex.hasSum_ofReal.mpr hs.alternating.hasSum).congr_fun fun n ↦ ?_
    rw [LSeries.term_of_ne_zero' hx0, chi_val, ZMod.χ₄_eq_neg_one_pow (by omega),
      show (2 * n + 1) / 2 = n by omega]
    simp [oddTerm, Complex.ofReal_cpow (show (0 : ℝ) ≤ 2 * n + 1 by positivity), div_eq_mul_inv]

private lemma beta_one : χ.LFunction 1 = (↑π : ℂ) / 4 := by
  let S := fun (x : ℝ) (n : ℕ) ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * oddTerm x k
  have lim : Tendsto (fun n ↦ S 1 n) atTop (𝓝 (π / 4)) := by
    simpa [S, oddTerm, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four
  have lim' : Tendsto (oddTerm 1) atTop (𝓝 0) := by
    unfold oddTerm
    simp only [Real.rpow_one, one_div]
    exact (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0 : ℝ) < 2))).inv_tendsto_atTop
  have bd (n : ℕ) : ‖χ.LFunction 1 - (S 1 n : ℂ)‖ ≤ oddTerm 1 n := by
    have hc : Continuous (fun x : ℝ ↦ χ.LFunction x) :=
      (DirichletCharacter.differentiable_LFunction chi_ne).continuous.comp Complex.continuous_ofReal
    have hS : Continuous (fun x ↦ S x n) := by
      unfold S oddTerm
      fun_prop (disch := intros; positivity)
    have ht : Continuous (fun x ↦ oddTerm x n) := by
      unfold oddTerm
      fun_prop (disch := intros; positivity)
    have h := (hc.sub (Complex.continuous_ofReal.comp hS)).norm.continuousWithinAt
      (s := Ioi 1) (x := 1)
    have ht' : Tendsto (fun x : ℝ ↦ ‖χ.LFunction x - (S x n : ℂ)‖) (𝓝[>] 1)
        (𝓝 ‖χ.LFunction (1 : ℝ) - (S 1 n : ℂ)‖) := h.tendsto
    rw [Complex.ofReal_one] at ht'
    refine le_of_tendsto_of_tendsto ht'
      (ht.continuousWithinAt (s := Ioi 1) (x := 1)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    rw [beta_series hx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply alternating_series_error_bound
    · intro i j hij
      unfold oddTerm
      gcongr
    · unfold oddTerm
      simpa [Function.comp_def] using (Real.summable_one_div_nat_rpow.mpr hx).comp_injective
        (show Function.Injective (fun n : ℕ ↦ 2 * n + 1) by intro i j e; dsimp at e; omega)
  have h := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub lim.ofReal).norm lim'
    (Eventually.of_forall bd)
  simpa [sub_eq_zero] using h

-- A local restriction on the valuations at the prime divisors.
private def ok (R : ℕ → ℕ → Prop) (n : ℕ) :=
  ∀ p ∈ n.primeFactors, R p (n.factorization p)

open scoped Classical in
private def coeff (R : ℕ → ℕ → Prop) (n : ℕ) : ℂ := if ok R n then 1 else 0

private lemma coeff_bd (R : ℕ → ℕ → Prop) (n : ℕ) : ‖coeff R n‖ ≤ 1 := by
  unfold coeff
  split <;> simp

private lemma coeff_mul (R : ℕ → ℕ → Prop) {m n : ℕ} (hc : m.Coprime n)
    (hm : m ≠ 0) (hn : n ≠ 0) : coeff R (m*n) = coeff R m * coeff R n := by
  have h : ok R (m*n) ↔ ok R m ∧ ok R n := by
    unfold ok
    rw [Nat.primeFactors_mul hm hn, Finset.forall_mem_union, Nat.factorization_mul hm hn]
    refine and_congr (forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_)
      (forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_)
    · have hpn : ¬p ∣ n := fun h ↦ Finset.disjoint_left.mp hc.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hn⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hpn]
    · have hpm : ¬p ∣ m := fun h ↦ Finset.disjoint_right.mp hc.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hm⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hpm]
  unfold coeff
  split_ifs <;> simp_all

open scoped Classical in
private lemma euler (R : ℕ → ℕ → Prop) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ∑' k : ℕ,
      if k = 0 ∨ R p k then (((p : ℕ) : ℂ) ^ (-s)) ^ k else 0)
      (LSeries (coeff R) s) := by
  let f := LSeries.term (coeff R) s
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 1 := by simp [f, coeff, ok]
  have hm : ∀ {m n}, Nat.Coprime m n → f (m*n) = f m * f n := by
    intro m n h
    by_cases a : m = 0
    · simp [a, h0]
    by_cases b : n = 0
    · simp [b, h0]
    simp only [f, LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs),
      coeff_mul R h a b, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, div_mul_div_comm]
  have ht : Summable f := LSeriesSummable_of_bounded_of_one_lt_re
    (fun n _ ↦ coeff_bd R n) hs
  refine (EulerProduct.eulerProduct_hasProd h1 hm ht.norm h0).congr_fun fun p ↦ ?_
  apply tsum_congr
  intro k
  have hpow := map_pow (riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs)) (p : ℕ) k
  change (((p : ℕ) ^ k : ℕ) : ℂ) ^ (-s) = (((p : ℕ) : ℂ) ^ (-s)) ^ k at hpow
  have ho : ok R ((p : ℕ)^k) ↔ k = 0 ∨ R p k := by
    by_cases hk : k = 0
    · simp [hk, ok]
    simp [ok, hk, Nat.primeFactors_pow _ hk, p.property.primeFactors,
      p.property.factorization_pow]
  rw [show f _ = _ from LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs)
      (coeff R) ((p : ℕ)^k), div_eq_mul_inv, ← Complex.cpow_neg, hpow]
  simp [coeff, ho, ite_mul]

private def twoSq (p k : ℕ) := p % 4 = 3 → Even k
private def inert (p _ : ℕ) := p % 4 = 3
private def D := LSeries (coeff inert)
private def B := LSeries (coeff twoSq)

private lemma inert_prod {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
      (1 - if (p : ℕ) % 4 = 3 then ((p : ℕ) : ℂ)^(-s) else 0)⁻¹) (D s) := by
  refine (euler inert hs).congr_fun fun p ↦ ?_
  by_cases h : (p : ℕ) % 4 = 3
  · simp only [inert, h, or_true, if_true]
    exact (tsum_geometric_of_norm_lt_one
      ((Complex.norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num))).symm
  · simp [inert, h]

private lemma D_ne {s : ℂ} (hs : 1 < s.re) : D s ≠ 0 := by
  let f := fun p : Nat.Primes ↦ if (p : ℕ) % 4 = 3 then ((p : ℕ) : ℂ)^(-s) else 0
  have hs' : Summable fun p ↦ ‖-f p‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
      ((summable_riemannZetaSummand hs).subtype (fun n ↦ n.Prime))
    intro p
    rw [norm_neg]
    unfold f
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  obtain ⟨z, hz⟩ := multipliable_one_add_of_summable hs'
  have he : D s * z = 1 := by
    refine ((inert_prod hs).mul hz).unique (hasProd_one.congr_fun fun p ↦ ?_)
    change (1 - f p)⁻¹ * (1 + -f p) = 1
    rw [← sub_eq_add_neg, inv_mul_cancel₀]
    have h : ‖f p‖ < 1 := by
      unfold f
      split
      · exact (Complex.norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num)
      · simp
    exact sub_ne_zero.mpr (fun e ↦ by rw [← e, norm_one] at h; exact lt_irrefl _ h)
  exact left_ne_zero_of_mul_eq_one he

private lemma product :
    ∃ P : ℝ, HasProd (fun p : Nat.Primes ↦ if (p : ℕ) % 4 = 3 then
      1 - 1 / ((p : ℕ) : ℝ)^2 else 1) P ∧ 0 < P ∧ D 2 * P = 1 := by
  let f := fun p : Nat.Primes ↦ if (p : ℕ) % 4 = 3 then - (1 / ((p : ℕ) : ℝ)^2) else 0
  have hs : Summable fun p ↦ ‖f p‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).subtype (fun n ↦ n.Prime))
    intro p
    change ‖f p‖ ≤ 1 / ((p : ℕ) : ℝ)^2
    unfold f
    split
    · rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity
  obtain ⟨P, hp⟩ := multipliable_one_add_of_summable hs
  have he : D 2 * P = 1 := by
    refine ((inert_prod (s := 2) (by norm_num)).mul
      (hp.map Complex.ofRealHom Complex.continuous_ofReal)).unique
        (hasProd_one.congr_fun fun p ↦ ?_)
    have h : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
    have h' : (1 : ℂ) - (((p : ℕ) : ℂ)^2)⁻¹ ≠ 0 := by
      have ht := Complex.ofReal_ne_zero.mpr (show (1 : ℝ) - (((p : ℕ) : ℝ)^2)⁻¹ ≠ 0 from
        sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ (by nlinarith : 1 < ((p : ℕ) : ℝ)^2)).ne')
      simpa using ht
    by_cases h3 : (p : ℕ) % 4 = 3
    · simp [f, h3, Complex.cpow_neg, Complex.cpow_ofNat, ← sub_eq_add_neg, h']
    · simp [f, h3]
  have hP : 0 ≤ P := by
    apply ge_of_tendsto hp
    filter_upwards with s
    apply Finset.prod_nonneg
    intro p _
    have h : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
    simp only [f]
    split
    · rw [← sub_eq_add_neg, sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith
    · norm_num
  refine ⟨P, hp.congr_fun fun p ↦ ?_, lt_of_le_of_ne hP ?_, he⟩
  · by_cases h : (p : ℕ) % 4 = 3 <;> simp [f, h, sub_eq_add_neg]
  · rintro rfl
    simp at he

private lemma even_geom {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, if k = 0 ∨ Even k then z^k else 0) = (1 - z^2)⁻¹ := by
  apply HasSum.tsum_eq
  rw [← add_zero (1 - z^2)⁻¹]
  apply HasSum.even_add_odd
  · have h : ‖z^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
    exact (hasSum_geometric_of_norm_lt_one h).congr_fun fun k ↦ by simp [pow_mul]
  · exact hasSum_zero.congr_fun fun k ↦ by simp

private lemma B_sq {s : ℂ} (hs : 1 < s.re) :
    B s ^ 2 = riemannZeta s * χ.LFunction s * D (2*s) * (1 - (2 : ℂ)^(-s))⁻¹ := by
  rw [χ.LFunction_eq_LSeries hs, sq]
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h := euler twoSq hs
  have h' := (((riemannZeta_eulerProduct_hasProd hs).mul
    (χ.LSeries_eulerProduct_hasProd hs)).mul (inert_prod (s := 2*s) (by
      simp; linarith))).mul (hasProd_ite_eq q (1 - (2 : ℂ)^(-s))⁻¹)
  refine (h.mul h).unique (h'.congr_fun fun p ↦ ?_)
  have hp := (Complex.norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have h2 : ((p : ℕ) : ℂ)^(-(2*s)) = (((p : ℕ) : ℂ)^(-s))^2 := by
    rw [← Complex.cpow_nat_mul]; push_cast; ring_nf
  rw [chi_val, h2]
  rcases p.property.eq_two_or_odd with hq|ho
  · have he : p = q := Subtype.ext hq
    subst p
    rw [if_pos (rfl : q = q)]
    norm_num [q] at hp
    simp [q, twoSq, tsum_geometric_of_norm_lt_one hp, ZMod.χ₄]
  have hn : p ≠ q := fun e ↦ by rw [e] at ho; norm_num [q] at ho
  rw [if_neg hn, mul_one]
  by_cases h3 : (p : ℕ) % 4 = 3
  · simp only [twoSq, h3, true_implies, even_geom hp, ZMod.χ₄_nat_three_mod_four h3,
      Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add, if_true]
    rw [← mul_inv (1 - ((p : ℕ) : ℂ)^(-s)) (1 + ((p : ℕ) : ℂ)^(-s)),
      show ∀ z : ℂ, (1-z)*(1+z) = 1-z^2 from fun z ↦ by ring]
  · have h1 : (p : ℕ) % 4 = 1 := by omega
    simp [twoSq, h3, ZMod.χ₄_nat_one_mod_four h1, tsum_geometric_of_norm_lt_one hp]

private def reg (s : ℂ) :=
  DirichletCharacter.LFunctionTrivChar₁ 1 s * χ.LFunction s * D (2*s) /
    ((1 - (2 : ℂ)^(-s)) * s^2)

private lemma reg_props {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ reg s ∧ reg s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro e; norm_num [e] at hs
  have h2 : 1 < (2*s).re := by simp; linarith
  have ha : AnalyticAt ℂ D (2*s) := by
    apply LSeries_analyticOnNhd
    refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const
      ⟨1, fun n _ ↦ coeff_bd inert n⟩) ?_
    exact_mod_cast h2
  have htwo : 1 - (2 : ℂ)^(-s) ≠ 0 := by
    have hn : ‖(2 : ℂ)^(-s)‖ < 1 := by
      have h := Complex.norm_natCast_cpow_of_pos (by decide : 0 < 2) (-s)
      norm_num at h
      rw [h]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact sub_ne_zero.mpr (fun e ↦ by rw [← e, norm_one] at hn; exact lt_irrefl _ hn)
  have hd := mul_ne_zero htwo (pow_ne_zero 2 hs0)
  constructor
  · exact ((((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt _).mul
      ((DirichletCharacter.differentiable_LFunction chi_ne).analyticAt _)).mul
      (ha.comp (analyticAt_const.mul analyticAt_id))).div
      ((analyticAt_const.sub (analyticAt_const.cpow analyticAt_id.neg
        (by norm_num [Complex.slitPlane]))).mul (analyticAt_id.pow 2)) hd
  · have hz : DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
      by_cases h : s = 1
      · subst s; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h]
      exact mul_ne_zero (sub_ne_zero.mpr h)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr h) hs)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hz
      (χ.LFunction_ne_zero_of_one_le_re (.inl chi_ne) hs)) (D_ne h2)) hd

private lemma reg_eq {s : ℂ} (hs : 1 < s.re) :
    reg s = (s-1) * (B s / s)^2 := by
  have hn : s ≠ 1 := fun e ↦ by simp [e] at hs
  rw [reg, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hn,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hn, div_pow, B_sq hs]
  simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul, div_eq_mul_inv, mul_inv]
  ring

private lemma reg_at_one {P : ℝ} (hp : 0 < P) (he : D 2 * P = 1) :
    reg 1 = (π : ℂ) * (↑(1 / √(2*P)) : ℂ)^2 := by
  have hp' : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hh : D 2 = (P : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left he
  have hs := congrArg Complex.ofReal (Real.sq_sqrt (show 0 ≤ 2*P by positivity))
  push_cast at hs
  rw [reg, DirichletCharacter.LFunctionTrivChar₁, Function.update_self, beta_one,
    mul_one (2 : ℂ), hh, Complex.cpow_neg, Complex.cpow_one, Complex.ofReal_div,
    Complex.ofReal_one, div_pow, hs]
  simp only [Nat.primeFactors_one, Finset.prod_empty, one_pow, one_mul, mul_one]
  field_simp
  ring

private def count (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (coeff twoSq n).re

private lemma count_mono : Monotone count := by
  intro x y h
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h)) ?_
  intro i _ _
  unfold coeff
  split <;> simp

private lemma count_nn (x : ℝ) : 0 ≤ count x := by
  apply Finset.sum_nonneg
  intro i _
  unfold coeff
  split <;> simp

private lemma count_le {x : ℝ} (hx : 0 ≤ x) : count x ≤ x := by
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (Complex.re_le_norm _).trans (coeff_bd _ _)
    _ ≤ x := by simpa [Nat.card_Icc] using Nat.floor_le hx

private def dens (u : ℝ) := count (exp u) * exp (-u)

private lemma dens_bd (u : ℝ) : 0 ≤ dens u ∧ dens u ≤ 1 := by
  refine ⟨mul_nonneg (count_nn _) (exp_pos _).le, ?_⟩
  exact (mul_le_mul_of_nonneg_right (count_le (exp_pos u).le) (exp_pos (-u)).le).trans
    (by rw [← exp_add]; simp)

private lemma dens_meas : Measurable dens :=
  (count_mono.measurable.comp Real.measurable_exp).mul (by fun_prop)

private def lap (g : ℝ → ℝ) (z : ℂ) :=
  ∫ x : ℝ in Ioi 0, (g x : ℂ) * Complex.exp (-(z*x))

private lemma lap_dens {z : ℂ} (hz : 0 < z.re) :
    lap dens z = B (1+z) / (1+z) := by
  have hs : 1 < (1+z).re := by simpa
  have hn := Complex.ne_zero_of_one_lt_re hs
  have ho : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, ‖coeff twoSq k‖)
      =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.isBigO_of_le
    intro n
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)),
      Real.rpow_one, Real.norm_of_nonneg (by positivity)]
    exact (Finset.sum_le_sum (fun k (_ : k ∈ Finset.Icc 1 n) ↦ coeff_bd twoSq k)).trans
      (by simp [Nat.card_Icc])
  rw [B, LSeries_eq_mul_integral' _ zero_le_one hs ho, mul_div_cancel_left₀ _ hn]
  have h := integral_comp_exp_Ioi (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coeff twoSq k) *
    (t : ℂ)^(-((1+z)+1))) 0
  rw [exp_zero] at h
  rw [← h, lap]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  have he : (count (exp u) : ℂ) = ∑ k ∈ Finset.Icc 1 ⌊exp u⌋₊, coeff twoSq k := by
    rw [count, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold coeff
    split <;> simp
  dsimp only
  rw [dens, Complex.ofReal_mul, he, Complex.real_smul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (exp_pos u).ne'), ← Complex.ofReal_log (exp_pos u).le,
    log_exp, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [mul_assoc, ← Complex.exp_add, ← mul_assoc, mul_comm (Complex.exp _),
    mul_assoc, ← Complex.exp_add]
  congr 2
  ring

-- Differentiation gives a singularity of order 3/2, integrable at infinity
-- on the rescaled Fourier line.
private def light (g : ℝ → ℝ) :=
  Measurable g ∧ ∀ x : ℝ, 0 < x → 0 ≤ g x ∧ g x ≤ 1+x

private lemma poly_int {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x^k * exp (-b*x)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k : ℝ))
    (by norm_num : (0:ℝ) < 1) hb

private lemma lap_int {g : ℝ → ℝ} (hg : light g) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ (g x : ℂ) * Complex.exp (-(z*x))) (Ioi 0) := by
  have hm := hg.1
  refine Integrable.mono' ((poly_int hz 0).add (poly_int hz 1)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  simp only [Pi.add_apply, norm_mul, Complex.norm_of_nonneg (hg.2 x hx).1, Complex.norm_exp,
    Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, pow_zero, pow_one, ← add_mul, neg_mul]
  exact mul_le_mul_of_nonneg_right (hg.2 x hx).2 (exp_pos _).le

private lemma lap_deriv {g : ℝ → ℝ} (hg : light g) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (lap g) (-lap (fun x ↦ x*g x) z) z := by
  have hm := hg.1
  let S : Set ℂ := {w | z.re/2 < w.re}
  have hS : S ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show z.re/2 < z.re by linarith)
  let F' := fun (w : ℂ) (x : ℝ) ↦ -((↑(x*g x) : ℂ) * Complex.exp (-(w*x)))
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : ℝ) ↦ (g x : ℂ) * Complex.exp (-(w*x))) (F' := F') hS
    (Eventually.of_forall fun _ ↦ by fun_prop) (lap_int hg hz)
    (by unfold F'; fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      intro w (hw : z.re/2 < w.re)
      have hxg := hg.2 x hx
      simp only [F', norm_neg, norm_mul, Complex.norm_of_nonneg (mul_nonneg hx.le hxg.1),
        Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Pi.add_apply, pow_one, ← add_mul, neg_mul]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hxg.2 hx.le])
    ((poly_int (half_pos hz) 1).add (poly_int (half_pos hz) 2)) (by
      filter_upwards with x
      intro w _
      convert! (((hasDerivAt_id' w).mul_const (x : ℂ)).neg.cexp.const_mul (g x : ℂ)) using 1
      simp only [F', Complex.ofReal_mul, Pi.neg_apply]
      ring)
  simpa only [F', integral_neg] using! H.2

private lemma lap_ana {g : ℝ → ℝ} (hg : light g) :
    AnalyticOnNhd ℂ (lap g) {z | 0 < z.re} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (lap_deriv hg hz).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)

private lemma lap_real (g : ℝ → ℝ) (x : ℝ) :
    lap g x = ↑(∫ u : ℝ in Ioi 0, g u * exp (-(x*u))) := by
  rw [lap, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]

private lemma sqrt_light : light Real.sqrt := by
  refine ⟨by fun_prop, fun x hx ↦ ⟨by positivity, ?_⟩⟩
  nlinarith [Real.sq_sqrt hx.le, sq_nonneg (√x - 1)]

private lemma right_convex : Convex ℝ {z : ℂ | 0 < z.re} :=
  convex_halfSpace_gt Complex.reLm.isLinear 0

private lemma model_sq {z : ℂ} (hz : 0 < z.re) :
    z^3 * (lap Real.sqrt z)^2 = (π : ℂ)/4 := by
  have ha : AnalyticOnNhd ℂ (fun w ↦ w^3 * lap Real.sqrt w ^ 2) {w : ℂ | 0 < w.re} :=
    fun w hw ↦ (analyticAt_id.pow 3).mul ((lap_ana sqrt_light w hw).pow 2)
  refine ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    right_convex.isPreconnected (z₀ := 1) (by simp) ?_ hz
  have ht : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using Complex.continuous_ofReal.continuousWithinAt.tendsto (x := (1:ℝ))
        (s := Ioi 1)
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    simpa using hx.ne'
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hx' : 0 < x := by linarith
  rw [lap_real]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1/2 + 1) hx'
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    Real.rpow_add_one (by positivity : (1:ℝ)/x ≠ 0), ← Real.sqrt_eq_rpow] at h
  simp only [add_sub_cancel_right, ← Real.sqrt_eq_rpow] at h
  rw [h]
  have he : x^3 * (√(1/x) * (1/x) * (1/2 * √π))^2 = π/4 := by
    simp only [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1/x), Real.sq_sqrt pi_pos.le]
    field_simp
    ring
  exact_mod_cast he

private lemma model_ne {z : ℂ} (hz : 0 < z.re) : lap Real.sqrt z ≠ 0 := by
  intro h
  have he := model_sq hz
  rw [h, zero_pow (by decide), mul_zero] at he
  exact (div_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne') (by norm_num : (4:ℂ) ≠ 0)) he.symm

private def weight (x : ℝ) := x * dens x

private lemma weight_light : light weight := by
  refine ⟨measurable_id.mul dens_meas, fun x hx ↦
    ⟨mul_nonneg hx.le (dens_bd x).1, ?_⟩⟩
  unfold weight
  nlinarith [(dens_bd x).2]

private def A (z : ℂ) := reg (1+z)

private lemma A_props {z : ℂ} (hz : 0 ≤ z.re) : AnalyticAt ℂ A z ∧ A z ≠ 0 := by
  have h := reg_props (s := 1+z) (by simpa)
  exact ⟨h.1.comp (analyticAt_const.add analyticAt_id), h.2⟩

private lemma A_eq {z : ℂ} (hz : 0 < z.re) : A z = z * (lap dens z)^2 := by
  rw [A, reg_eq (by simpa), lap_dens hz, add_sub_cancel_left]

private def ratio (z : ℂ) := lap weight z / lap Real.sqrt z
private def R (z : ℂ) := (A z - z * deriv A z)^2 / ((π : ℂ) * A z)

private lemma R_cts {z : ℂ} (hz : 0 ≤ z.re) : ContinuousAt R z := by
  obtain ⟨ha, hn⟩ := A_props hz
  exact ((ha.continuousAt.sub (continuousAt_id.mul ha.deriv.continuousAt)).pow 2).div
    (continuousAt_const.mul ha.continuousAt) (mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne') hn)

private lemma ratio_cts {z : ℂ} (hz : 0 < z.re) : ContinuousAt ratio z :=
  (lap_ana weight_light z hz).continuousAt.div (lap_ana sqrt_light z hz).continuousAt (model_ne hz)

private lemma ratio_sq {z : ℂ} (hz : 0 < z.re) : (ratio z)^2 = R z := by
  have hg : light dens := ⟨dens_meas, fun x hx ↦
    ⟨(dens_bd x).1, (dens_bd x).2.trans (by linarith)⟩⟩
  have he : A =ᶠ[𝓝 z] fun w ↦ w * (lap dens w)^2 := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)]
      with w hw using A_eq hw
  have hd : deriv A z = (lap dens z)^2 + z * (2 * lap dens z * -lap weight z) := by
    have h := ((hasDerivAt_id' z).mul ((lap_deriv hg hz).pow 2)).congr_of_eventuallyEq he
    simpa using! h.deriv
  rw [ratio, div_pow, R, div_eq_div_iff (pow_ne_zero _ (model_ne hz))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne') (A_props hz.le).2), hd, A_eq hz]
  have hm : (π : ℂ) = 4 * (z^3 * (lap Real.sqrt z)^2) := by rw [model_sq hz]; ring
  rw [hm]
  ring

private lemma ratio_pos_real (x : ℝ) : 0 ≤ (ratio x).re := by
  rw [ratio, lap_real, lap_real, ← Complex.ofReal_div, Complex.ofReal_re]
  apply div_nonneg
  · exact setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (weight_light.2 u hu).1 (exp_pos _).le
  · exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦ by positivity

-- Fix the sign of the square root on a half-disk, using the positive real axis.
private lemma ratio_limit {c : ℝ} (hc : 0 < c) (h0 : reg 1 = (π : ℂ) * (c : ℂ)^2) :
    Tendsto ratio (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 (c : ℂ)) := by
  have hR : R 0 = (c : ℂ)^2 := by
    have hn := (A_props (z := 0) (by simp)).2
    rw [R, zero_mul, sub_zero, div_eq_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne') hn)]
    rw [A, add_zero, h0]
    ring
  have ht : Tendsto R (𝓝 0) (𝓝 ((c : ℂ)^2)) := hR ▸ (R_cts (z := 0) (by simp)).tendsto
  have hr : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < (R w).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp ht).eventually
      (lt_mem_nhds (by rw [← Complex.ofReal_pow, Complex.ofReal_re]; positivity))
  obtain ⟨r, hpos, hs⟩ := Metric.mem_nhds_iff.mp hr
  let S := {w : ℂ | 0 < w.re} ∩ Metric.ball (0:ℂ) r
  have hS : IsPreconnected S := (right_convex.inter (convex_ball _ _)).isPreconnected
  have ha : ↑(r/2) ∈ S := by
    refine ⟨half_pos hpos, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg (half_pos hpos).le]
    linarith
  have hsign (w : ℂ) (hw : w ∈ S) : 0 ≤ (ratio w).re := by
    by_contra! hn
    have hct : ContinuousOn (fun v ↦ (ratio v).re) S :=
      fun v hv ↦ (Complex.continuous_re.continuousAt.comp (ratio_cts hv.1)).continuousWithinAt
    obtain ⟨v,hv,hv0⟩ := hS.intermediate_value hw ha hct
      (show 0 ∈ Icc _ _ from ⟨hn.le, ratio_pos_real _⟩)
    have h : 0 < (R v).re := hs hv.2
    change (ratio v).re = 0 at hv0
    rw [← ratio_sq hv.1, sq, Complex.mul_re, hv0] at h
    nlinarith [sq_nonneg (ratio v).im]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hpos),
    mem_nhdsWithin_of_mem_nhds (Metric.tendsto_nhds.mp ht (ε*c) (by positivity))] with w hw hb h
  rw [dist_eq_norm, ← ratio_sq hw, sq_sub_sq, norm_mul] at h
  have hl : c ≤ ‖ratio w + c‖ :=
    le_trans (by simp [hsign w ⟨hw,hb⟩]) (Complex.re_le_norm _)
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans_lt
    (by rwa [mul_comm] at h)) hc.le

private def line (y : ℝ) := 1 + (↑(2*π*y) : ℂ) * Complex.I

private lemma line_re (y : ℝ) : (line y).re = 1 := by simp [line]

private lemma line_pos (y : ℝ) {t : ℝ} (ht : 0 < t) : 0 < (line y / t).re := by
  rw [Complex.div_ofReal_re, line_re]
  positivity

private def damp (g : ℝ → ℝ) (t u : ℝ) := g u * exp (-(u/t)) / √t

private lemma damp_int {g : ℝ → ℝ} (hg : light g) (hg0 : ∀ u ≤ 0, g u = 0)
    {t : ℝ} (ht : 0 < t) : Integrable (fun u ↦ (damp g t u : ℂ)) := by
  have h := (integrable_indicator_iff measurableSet_Ioi).mpr
    (lap_int hg (z := ↑(1/t)) (by rw [Complex.ofReal_re]; positivity))
  refine (h.div_const (↑√t : ℂ)).congr (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : 0 < u
  · rw [indicator_of_mem (mem_Ioi.mpr hu)]
    simp [damp, Complex.ofReal_exp, div_eq_mul_inv, mul_comm]
  · simp [damp, hu, hg0 u (not_lt.mp hu)]

private lemma damp_transform (g : ℝ → ℝ) (hg0 : ∀ u ≤ 0, g u = 0)
    (t y : ℝ) :
    𝓕 (fun u ↦ (damp g t u : ℂ)) (y/t) = lap g (line y / t) / (↑√t : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, lap,
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro u hu; rw [hg0 u (le_of_not_gt hu), Complex.ofReal_zero, zero_mul]),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with u
  simp only [smul_eq_mul, damp, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, mul_div_assoc', mul_left_comm (Complex.exp _) (↑(g u) : ℂ),
    ← Complex.exp_add]
  congr 3
  unfold line
  push_cast
  ring

private lemma weight_zero (u : ℝ) (hu : u ≤ 0) : weight u = 0 := by
  rcases hu.eq_or_lt with rfl|h
  · simp [weight]
  have h0 : ⌊exp u⌋₊ = 0 := Nat.floor_eq_zero.mpr (by simpa)
  simp [weight, dens, count, h0]

private def model (u : ℝ) : ℂ := ↑(damp Real.sqrt 1 u)

private lemma model_int : Integrable model :=
  damp_int sqrt_light (fun _ h ↦ Real.sqrt_eq_zero_of_nonpos h) one_pos

private lemma model_transform (y : ℝ) : 𝓕 model y = lap Real.sqrt (line y) := by
  simpa using! damp_transform Real.sqrt
    (fun _ h ↦ Real.sqrt_eq_zero_of_nonpos h) 1 y

private lemma model_scale (w : ℂ) {t : ℝ} (ht : 0 < t) :
    lap Real.sqrt (w/t) = t * (↑√t : ℂ) * lap Real.sqrt w := by
  have e := integral_comp_mul_left_Ioi (fun u : ℝ ↦ (↑√u : ℂ) *
    Complex.exp (-(w/t * u))) 0 ht
  rw [mul_zero, Complex.real_smul, Complex.ofReal_inv] at e
  rw [lap, mul_assoc]
  apply mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'))
  rw [← e, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht.ne'), lap,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Real.sqrt_mul ht.le, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc,
    ← mul_assoc (w/t), div_mul_cancel₀ _ ht']

private lemma transform_ratio (y : ℝ) {t : ℝ} (ht : 0 < t) :
    𝓕 (fun u ↦ (damp weight t u : ℂ)) (y/t) / t =
      ratio (line y / t) * 𝓕 model y := by
  rw [damp_transform weight weight_zero, ratio, model_transform, model_scale _ ht]
  have h := model_ne (z := line y) (by rw [line_re]; norm_num)
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  have hsq := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  field_simp

private lemma model_transform_int : Integrable (𝓕 model) := by
  have hb : Integrable (fun y : ℝ ↦ (1 + ‖y‖^2) ^ (-(3/2:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  have hb' := (integrable_comp_mul_left_iff _ (by positivity : 2*π ≠ 0)).mpr hb
  have hc : Continuous (𝓕 model) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ model_int
  refine Integrable.mono' (hb'.const_mul (√(π/4))) hc.aestronglyMeasurable ?_
  filter_upwards with y
  rw [model_transform]
  have h := congrArg norm (model_sq (z := line y) (by rw [line_re]; norm_num))
  rw [norm_mul, norm_pow, norm_pow, norm_div, Complex.norm_of_nonneg pi_pos.le] at h
  norm_num at h
  have e : ‖line y‖^2 = 1 + ‖2*π*y‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, line_re, Real.norm_eq_abs, sq_abs]
    simp [line, sq]
  have hn : 0 < ‖line y‖ := norm_pos_iff.mpr (by
    intro h0; have := line_re y; simp [h0] at this)
  rw [← e, ← Real.rpow_natCast_mul hn.le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hn.le,
    show (↑(2:ℕ) : ℝ) * (-(3/2)/2) * ↑(2:ℕ) = -↑(3:ℕ) by norm_num,
    Real.rpow_neg hn.le, Real.rpow_natCast]
  exact le_of_eq (by rw [← h]; field_simp)

-- A nonnegative integrable kernel with compactly supported frequency window.
open scoped ContDiff in
private lemma kernel :
    ∃ (K : ℝ → ℝ) (φ : ℝ → ℂ), Integrable K ∧ (∀ y, 0 ≤ K y) ∧
      0 < (∫ y, K y) ∧ Continuous φ ∧ HasCompactSupport φ ∧
      (∀ y, 𝓕 φ y = (K y : ℂ)) ∧ φ 0 = ↑(∫ y, K y) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f := fun x ↦ (b x : ℂ)
  have hf : HasCompactSupport f :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  let F := hf.toSchwartzMap hd
  let g := fun x ↦ f (-x)
  have hg : HasCompactSupport g := hf.comp_homeomorph (Homeomorph.neg ℝ)
  have hgc : Continuous g := hd.continuous.comp continuous_neg
  have hfi : Integrable f := hd.continuous.integrable_of_hasCompactSupport hf
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hg
  let L := ContinuousLinearMap.mul ℂ ℂ
  let φ := convolution f g L volume
  have hφ : Continuous φ := hg.continuous_convolution_right L hfi.locallyIntegrable hgc
  have hcφ : HasCompactSupport φ := hf.convolution L hg
  let K := fun y ↦ ‖𝓕 F y‖^2
  have hK : Integrable K := by
    have h := (𝓕 F).integrable (μ := volume)
    simp only [K, sq]
    exact h.norm.mul_bdd h.norm.1 (Eventually.of_forall fun x ↦ by
      rw [norm_norm]; exact (𝓕 F).norm_le_seminorm ℂ x)
  have hpos : 0 < ∫ y, K y := by
    rw [show (∫ y, K y) = _ from F.integral_norm_sq_fourier]
    have he : F 0 = 1 := by
      change (b 0 : ℂ) = 1
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
    apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ))
      (F.continuous.norm.pow 2) _ (fun _ ↦ sq_nonneg _) (by simp [he])
    simp only [sq]
    exact F.integrable.norm.mul_bdd F.integrable.norm.1 (Eventually.of_forall fun x ↦ by
      rw [norm_norm]; exact F.norm_le_seminorm ℂ x)
  have he (y : ℝ) : 𝓕 φ y = (K y : ℂ) := by
    have hconj : 𝓕 g y = (starRingEnd ℂ) (𝓕 f y) := by
      rw [show 𝓕 g = 𝓕⁻ f from (Real.fourierInv_eq_fourier_comp_neg f).symm,
        Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,
        Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
      apply integral_congr_ae
      filter_upwards with u
      norm_num [smul_eq_mul, f, ← Complex.exp_conj]
      left
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    rw [show 𝓕 φ y = _ from Real.fourier_mul_convolution_eq hfi hgi y,
      hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  refine ⟨K, φ, hK, fun _ ↦ sq_nonneg _, hpos, hφ, hcφ, he, ?_⟩
  have hi : Integrable (𝓕 φ) := by
    simp_rw [show 𝓕 φ = fun y ↦ (K y : ℂ) from funext he]
    exact hK.ofReal
  rw [← (hφ.integrable_of_hasCompactSupport hcφ).fourierInv_fourier_eq hi
    (hφ.continuousAt (x := 0)), Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul, ← integral_complex_ofReal]
  simp [he]

private def wave (x : ℝ) := Complex.exp (↑(2*π*x) * Complex.I)

private lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma shift_transform (h : ℝ → ℂ) (a y : ℝ) {r t : ℝ} (hr : 0 < r) :
    𝓕 (fun v ↦ h (a + v/r)) (y / (r*t)) =
      (r : ℂ) * (wave (a*(y/t)) * 𝓕 h (y/t)) := by
  let G := fun v ↦ Complex.exp (↑(-2*π*v*(y/t)) * Complex.I) * h v
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  change _ = (r : ℂ) * (wave _ * ∫ v, G v)
  have he := Measure.integral_comp_div (fun v ↦ G (a+v)) r
  rw [integral_add_left_eq_self, abs_of_pos hr, Complex.real_smul] at he
  rw [mul_left_comm, ← he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [smul_eq_mul, G, wave, ← mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

private lemma window_integral {K : ℝ → ℝ} {φ : ℝ → ℂ} (hi : Integrable φ)
    (he : ∀ y, 𝓕 φ y = (K y : ℂ)) (d : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ↑(∫ v, K v * damp weight t (t+d+v/r)) =
      ∫ y, φ (y/(r*t)) * wave ((t+d)*(y/t)) * ratio (line y / t) * 𝓕 model y := by
  let h := fun u ↦ (damp weight t u : ℂ)
  let g := fun v ↦ h (t+d+v/r)
  have hg : Integrable g := (integrable_comp_div_iff _ hr.ne').mpr
    ((damp_int weight_light weight_zero ht).comp_add_left _)
  have swap : (∫ v, 𝓕 φ v * g v) = ∫ y, φ y * 𝓕 g y := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hi hg
  have hc := Measure.integral_comp_div (fun y ↦ φ y * 𝓕 g y) (r*t)
  rw [abs_of_pos (mul_pos hr ht), Complex.real_smul, ← swap] at hc
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul, ← he]
  change (∫ v, 𝓕 φ v * g v) = _
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos hr ht).ne')
  rw [← hc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [show 𝓕 g (y/(r*t)) = _ from shift_transform h (t+d) y hr,
    mul_assoc (_ * wave _), ← transform_ratio y ht, Complex.ofReal_mul]
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  unfold h
  field_simp

private lemma window_bound {φ : ℝ → ℂ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, ∀ t ≥ (1:ℝ), ∀ y : ℝ, ‖φ (y/(r*t))‖ * ‖ratio (line y/t)‖ ≤ M := by
  let S := Icc (0:ℝ) 1 ×ˢ tsupport φ
  let Z := fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (↑(2*π*r*p.2) : ℂ)*Complex.I
  have hZ : Continuous Z := by unfold Z; fun_prop
  have hs : IsCompact S := isCompact_Icc.prod hk.isCompact
  have hR : ContinuousOn (R ∘ Z) S := by
    intro p hp
    have h : 0 ≤ (Z p).re := by simpa [Z] using hp.1.1
    exact ((R_cts h).comp hZ.continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hR
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
  have hb := (norm_nonneg _).trans (hB 0)
  refine ⟨B*√C, fun t ht y ↦ ?_⟩
  by_cases h : φ (y/(r*t)) = 0
  · rw [h, norm_zero, zero_mul]; positivity
  have ht' : 0 < t := by linarith
  have hp : (1/t, y/(r*t)) ∈ S := by
    refine ⟨⟨by positivity, (div_le_iff₀ ht').mpr (by simpa)⟩, ?_⟩
    exact subset_closure (s := Function.support φ) h
  have he : Z (1/t, y/(r*t)) = line y/t := by
    simp only [Z, line]
    push_cast
    have := Complex.ofReal_ne_zero.mpr ht'.ne'
    have := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
  specialize hC _ hp
  rw [Function.comp_apply, he, ← ratio_sq (line_pos y ht'), norm_pow] at hC
  exact mul_le_mul (hB _) (Real.le_sqrt_of_sq_le hC) (norm_nonneg _) hb

private lemma wave_integral :
    (∫ y, wave y * 𝓕 model y) = (↑(exp (-1)) : ℂ) := by
  have h : Continuous model := by unfold model damp; fun_prop
  have he := model_int.fourierInv_fourier_eq model_transform_int (h.continuousAt (x := 1))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at he
  simpa [model, damp, wave, smul_eq_mul] using he

private lemma window_limit {c : ℝ} (hc : 0 < c) (h0 : reg 1 = (π : ℂ) * (c : ℂ)^2)
    {K : ℝ → ℝ} {φ : ℝ → ℂ} (hφ : Continuous φ) (hk : HasCompactSupport φ)
    (he : ∀ y, 𝓕 φ y = (K y : ℂ)) (hφ0 : φ 0 = ↑(∫ y, K y))
    (d : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ ∫ v, K v * damp weight t (t+d+v/r)) atTop
      (𝓝 ((∫ y, K y) * (c * exp (-1)))) := by
  obtain ⟨M,hM⟩ := window_bound hφ hk hr
  let f := fun (t y : ℝ) ↦ φ (y/(r*t)) * wave ((t+d)*(y/t)) * ratio (line y/t) * 𝓕 model y
  let F := fun y ↦ φ 0 * wave y * (c : ℂ) * 𝓕 model y
  have hf : Tendsto (fun t ↦ ∫ y, f t y) atTop (𝓝 (∫ y, F y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ M * ‖𝓕 model y‖) ?_ ?_ (model_transform_int.norm.const_mul M) ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have hrc : Continuous (fun y ↦ ratio (line y/t)) := by
        refine continuous_iff_continuousAt.mpr fun y ↦ (ratio_cts (line_pos y ht)).comp
          (f := fun v ↦ line v/t) ?_
        unfold line
        fun_prop
      have hm : Continuous (𝓕 model) := VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (innerSL ℝ).continuous₂ model_int
      unfold f
      exact Continuous.aestronglyMeasurable (by unfold wave; fun_prop)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      filter_upwards with y
      simp only [f, norm_mul, wave_norm, mul_one]
      exact mul_le_mul_of_nonneg_right (hM t ht y) (norm_nonneg _)
    · filter_upwards with y
      have hl : Tendsto (fun t : ℝ ↦ line y / t) atTop (𝓝[{z : ℂ | 0 < z.re}] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.const_mul (line y)
        filter_upwards [eventually_gt_atTop 0] with t ht using line_pos y ht
      have hw : Tendsto (fun t : ℝ ↦ (t+d)*(y/t)) atTop (𝓝 y) := by
        have h : Tendsto (fun t : ℝ ↦ y + d*(y/t)) atTop (𝓝 y) := by
          simpa using (tendsto_const_nhds (x := y)).add
            ((tendsto_const_nhds (x := y)).div_atTop tendsto_id |>.const_mul d)
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        field_simp
      have hwa : Continuous wave := by unfold wave; fun_prop
      have hp : Tendsto (fun t : ℝ ↦ y/(r*t)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hr)
      exact (((hφ.continuousAt.tendsto.comp hp).mul (hwa.continuousAt.tendsto.comp hw)).mul
        ((ratio_limit hc h0).comp hl)).mul_const _
  have hval : (∫ y, F y) = (↑((∫ y, K y) * (c * exp (-1))) : ℂ) := by
    have hF : F = fun y ↦ (φ 0 * (c:ℂ)) * (wave y * 𝓕 model y) := by
      funext y; unfold F; ring
    rw [hF, integral_const_mul, wave_integral, hφ0]
    push_cast
    ring
  rw [hval] at hf
  have h' : Tendsto (fun t : ℝ ↦ (↑(∫ v, K v * damp weight t (t+d+v/r)) : ℂ)) atTop
      (𝓝 (↑((∫ y, K y) * (c * exp (-1))) : ℂ)) := by
    refine hf.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using
      (window_integral (hφ.integrable_of_hasCompactSupport hk) he d hr ht).symm
  exact Complex.continuous_re.continuousAt.tendsto.comp h'

private def cut (K : ℝ → ℝ) (δ r : ℝ) :=
  {v : ℝ | |v| ≤ r*δ}.indicator K

private lemma cut_int {K : ℝ → ℝ} (hi : Integrable K) (δ r : ℝ) :
    Integrable (cut K δ r) :=
  hi.indicator (measurableSet_le measurable_id.abs measurable_const)

private lemma cut_limit {K : ℝ → ℝ} (hi : Integrable K) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun r ↦ ∫ v, cut K δ r v) atTop (𝓝 (∫ v, K v)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
    fun r ↦ (cut_int hi δ r).1) ?_ hi.norm ?_
  · filter_upwards with r
    filter_upwards with v
    simp only [cut, Set.indicator, mem_ofPred_eq]
    split <;> simp
  · filter_upwards with v
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (|v|/δ)] with r hr
    exact (indicator_of_mem (show v ∈ {v : ℝ | |v| ≤ r*δ} from (div_le_iff₀ hd).mp hr) K).symm

private lemma damp_nn (t u : ℝ) : 0 ≤ damp weight t u := by
  have h : 0 ≤ weight u := by
    rcases le_or_gt u 0 with hu|hu
    · exact (weight_zero _ hu).ge
    exact (weight_light.2 u hu).1
  unfold damp
  positivity

private lemma damp_basic {t : ℝ} (ht : 0 < t) (u : ℝ) : damp weight t u ≤ √t := by
  rcases le_or_gt u 0 with hu|hu
  · simp [damp, weight_zero u hu]
  rw [damp, div_le_iff₀ (by positivity), Real.mul_self_sqrt ht.le, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have h : weight u ≤ u := by unfold weight; nlinarith [(dens_bd u).2]
  exact h.trans ((div_le_iff₀' ht).mp (by linarith [Real.add_one_le_exp (u/t)]))

private lemma avg_int {K : ℝ → ℝ} (hi : Integrable K) {t : ℝ} (ht : 0 < t)
    (d r : ℝ) : Integrable (fun v ↦ K v * damp weight t (t+d+v/r)) := by
  have hm := weight_light.1
  refine hi.mul_bdd (c := √t) (by unfold damp; fun_prop) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (damp_nn _ _)]
  exact damp_basic ht _

private lemma damp_step {u v t δ : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ u+2*δ) :
    damp weight t u ≤ damp weight t v * exp (4*δ) := by
  have ht' : 0 < t := by linarith
  have hd : 0 ≤ δ := by linarith
  have hs : (v-u)/t ≤ 2*δ := by
    rw [div_le_iff₀ ht']
    nlinarith
  have he : -u + -(u/t) ≤ -v + -(v/t) + 4*δ := by
    rw [sub_div] at hs
    linarith
  have hp := count_mono (exp_le_exp.mpr huv)
  have hn := count_nn (exp u)
  have hn' := count_nn (exp v)
  simp only [damp, weight, dens, ← mul_assoc, div_mul_eq_mul_div]
  rw [mul_assoc (u * _), ← Real.exp_add, mul_assoc (v * _), ← Real.exp_add,
      mul_assoc (v * _), ← Real.exp_add]
  have hv' : 0 ≤ v := hu.trans huv
  gcongr

private lemma diagonal {t : ℝ} (ht : 0 < t) :
    damp weight t t = √t * dens t * exp (-1) := by
  rw [damp, weight, div_self ht.ne', div_eq_iff (by positivity)]
  have h := Real.sq_sqrt ht.le
  linear_combination dens t * exp (-1) * (-h)

private lemma damp_uniform {L : ℝ}
    (hu : ∀ b > L, ∀ᶠ t : ℝ in atTop, damp weight t t < b) :
    ∃ M : ℝ, ∀ t > (0:ℝ), ∀ u : ℝ, damp weight t u ≤ M := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hu (L+1) (by linarith))
  let M := max (√T) ((L+1)/exp (-1))
  have hm : 0 ≤ M := (sqrt_nonneg _).trans (le_max_left _ _)
  have hb (u : ℝ) (hp : 0 < u) : √u * dens u ≤ M := by
    rcases le_total T u with h|h
    · refine le_max_of_le_right ((le_div_iff₀ (exp_pos _)).mpr ?_)
      rw [← diagonal hp]
      exact (hT _ h).le
    · refine le_max_of_le_left (le_trans ?_ (Real.sqrt_le_sqrt h))
      exact mul_le_of_le_one_right (sqrt_nonneg _) (dens_bd u).2
  refine ⟨M, fun t ht u ↦ ?_⟩
  rcases le_or_gt u 0 with h|h
  · simpa [damp, weight_zero u h] using hm
  have hs : √(u/t) * exp (-(u/t)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    have hg := (sqrt_light.2 (u/t) (by positivity)).2
    linarith [Real.add_one_le_exp (u/t)]
  calc
    _ = (√u * dens u) * (√(u/t) * exp (-(u/t))) := by
      rw [damp, weight, Real.sqrt_div h.le]
      have he := Real.sq_sqrt h.le
      field_simp
      ring_nf
      rw [he, mul_comm]
    _ ≤ M := (mul_le_of_le_one_right
      (mul_nonneg (sqrt_nonneg _) (dens_bd u).1) hs).trans (hb u h)

-- Positivity and monotonicity remove the Fourier window in both directions.
private lemma unsmooth {K : ℝ → ℝ} (hi : Integrable K) (hn : ∀ v, 0 ≤ K v)
    (hm : 0 < ∫ v, K v) {L : ℝ}
    (hw : ∀ d : ℝ, ∀ r > (0:ℝ), Tendsto
      (fun t : ℝ ↦ ∫ v, K v * damp weight t (t+d+v/r)) atTop
      (𝓝 ((∫ v, K v) * L))) :
    Tendsto (fun t ↦ damp weight t t) atTop (𝓝 L) := by
  let m := ∫ v, K v
  have hu (b : ℝ) (hb : L < b) : ∀ᶠ t : ℝ in atTop, damp weight t t < b := by
    by_contra h
    have he (δ : ℝ) (hd : 0 < δ) : m*b ≤ m*L*exp (4*δ) := by
      refine le_of_tendsto ((cut_limit hi hd).mul_const b) ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      refine ge_of_tendsto_of_frequently ((hw δ r hr).mul_const (exp (4*δ))) ?_
      refine ((not_eventually.mp h).and_eventually (eventually_ge_atTop 1)).mono ?_
      rintro t ⟨hbt,ht⟩
      have ht' : 0 < t := by linarith
      rw [← integral_mul_const, ← integral_mul_const]
      refine integral_mono ((cut_int hi δ r).mul_const _)
        ((avg_int hi ht' δ r).mul_const _) fun v ↦ ?_
      by_cases hv : |v| ≤ r*δ
      · have ha : |v/r| ≤ δ := by rwa [abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm δ]
        obtain ⟨h₁,h₂⟩ := abs_le.mp ha
        have hs := damp_step (u := t) (v := t+δ+v/r) (δ := δ) ht
          ht'.le (by linarith) (by linarith)
        rw [cut, indicator_of_mem (show v ∈ {v : ℝ | |v| ≤ r*δ} from hv), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((not_lt.mp hbt).trans hs) (hn v)
      · rw [cut, indicator_of_notMem (show v ∉ {v : ℝ | |v| ≤ r*δ} from hv), zero_mul]
        exact mul_nonneg (mul_nonneg (hn _) (damp_nn _ _)) (exp_pos _).le
    have hh : m*b ≤ m*L*exp (4*0) :=
      ge_of_tendsto (f := fun δ : ℝ ↦ m*L*exp (4*δ)) (x := 𝓝[>] 0)
        (Continuous.continuousWithinAt (by fun_prop)).tendsto
        (eventually_mem_nhdsWithin.mono fun δ hδ ↦ he δ hδ)
    simp only [mul_zero, exp_zero, mul_one] at hh
    exact (mul_lt_mul_of_pos_left hb hm).not_ge hh
  obtain ⟨M,hM⟩ := damp_uniform hu
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, hu⟩
  by_contra h
  have he (δ : ℝ) (hd : 0 < δ) : m*L ≤ m*(b*exp (4*δ)) := by
    have hl : Tendsto (fun r ↦ (∫ v, cut K δ r v) * (b*exp (4*δ)) +
        (m - ∫ v, cut K δ r v) * M) atTop (𝓝 (m*(b*exp (4*δ)))) := by
      have ht := cut_limit hi hd
      simpa [m] using (ht.mul_const (b*exp (4*δ))).add
        ((tendsto_const_nhds (x := m) |>.sub ht).mul_const M)
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    refine le_of_tendsto_of_frequently (hw (-δ) r hr) ?_
    refine ((not_eventually.mp h).and_eventually
      ((eventually_ge_atTop 1).and (eventually_ge_atTop (2*δ)))).mono ?_
    rintro t ⟨hbt,ht,htd⟩
    have ht' : 0 < t := by linarith
    have hcut := cut_int hi δ r
    unfold m
    rw [← integral_sub hi hcut, ← integral_mul_const, ← integral_mul_const,
      ← integral_add (hcut.mul_const _) ((hi.sub' hcut).mul_const _)]
    refine integral_mono (avg_int hi ht' (-δ) r)
      ((hcut.mul_const _).add ((hi.sub' hcut).mul_const _)) fun v ↦ ?_
    dsimp only [Pi.add_apply]
    by_cases hv : |v| ≤ r*δ
    · have ha : |v/r| ≤ δ := by rwa [abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm δ]
      obtain ⟨h₁,h₂⟩ := abs_le.mp ha
      have hs := damp_step (u := t + -δ + v/r) (v := t) (δ := δ) ht
        (by linarith) (by linarith) (by linarith)
      rw [cut, indicator_of_mem (show v ∈ {v : ℝ | |v| ≤ r*δ} from hv), sub_self,
        zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hs.trans
        (mul_le_mul_of_nonneg_right (not_lt.mp hbt) (exp_pos _).le)) (hn v)
    · rw [cut, indicator_of_notMem (show v ∉ {v : ℝ | |v| ≤ r*δ} from hv),
        zero_mul, sub_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (hM t ht' _) (hn v)
  have hh : m*L ≤ m*(b*exp (4*0)) :=
    ge_of_tendsto (f := fun δ : ℝ ↦ m*(b*exp (4*δ))) (x := 𝓝[>] 0)
      (Continuous.continuousWithinAt (by fun_prop)).tendsto
      (eventually_mem_nhdsWithin.mono fun δ hδ ↦ he δ hδ)
  simp only [mul_zero, exp_zero, mul_one] at hh
  exact (mul_lt_mul_of_pos_left hb hm).not_ge hh

private lemma count_limit {c : ℝ} (hc : 0 < c) (h0 : reg 1 = (π : ℂ) * (c : ℂ)^2) :
    Tendsto (fun x ↦ count x * √(log x) / x) atTop (𝓝 c) := by
  obtain ⟨K,φ,hi,hn,hm,hφ,hk,he,hφ0⟩ := kernel
  have hd := unsmooth hi hn hm (L := c * exp (-1))
    (fun d _ hr ↦ window_limit hc h0 hφ hk he hφ0 d hr)
  have h := (hd.comp Real.tendsto_log_atTop).div_const (exp (-1))
  rw [mul_div_cancel_right₀ _ (exp_pos _).ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hp : 0 < x := by linarith
  rw [Function.comp_apply, diagonal (log_pos hx), mul_div_cancel_right₀ _ (exp_pos _).ne',
    dens, exp_neg, exp_log hp]
  ring

private def positive (x : ℝ) : Set ℕ :=
  {k : ℕ | 0 < k ∧ (k : ℝ) < x ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a^2+b^2}

private lemma ok_iff (n : ℕ) : ok twoSq n ↔ ∃ a b : ℕ, n = a^2+b^2 := by
  rw [Nat.eq_sq_add_sq_iff]
  unfold ok twoSq
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]

-- At most the endpoint and the perfect squares are lost.
private lemma count_sandwich {x : ℝ} (hx : 0 ≤ x) :
    ((positive x).ncard : ℝ) ≤ count x ∧ count x ≤ (positive x).ncard + (√x+2) := by
  classical
  let S := (Finset.Icc 1 ⌊x⌋₊).filter (ok twoSq)
  have hc : count x = (S.card : ℝ) := by
    unfold count S
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    unfold coeff
    split <;> simp
  rw [hc]
  have hsub : positive x ⊆ (S : Set ℕ) := by
    rintro n ⟨hn,hl,a,b,_,_,e⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, Nat.le_floor hl.le⟩,
      (ok_iff n).mpr ⟨a,b,e⟩⟩
  have hf := S.finite_toSet.subset hsub
  constructor
  · exact_mod_cast (Set.ncard_le_ncard hsub S.finite_toSet).trans_eq (Set.ncard_coe_finset S)
  let Q := (fun a : ℕ ↦ a^2) '' Iic ⌊√x⌋₊
  have hq : Q.Finite := (finite_Iic _).image _
  have hs : (S : Set ℕ) ⊆ positive x ∪ insert ⌊x⌋₊ Q := by
    intro n hn
    obtain ⟨hi,ho⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hi
    have hle := (Nat.le_floor_iff hx).mp hn2
    by_cases he : n = ⌊x⌋₊
    · exact Or.inr (Or.inl he)
    have hlt : (n : ℝ) < x := hle.lt_of_ne (fun e ↦ he (by rw [← e, Nat.floor_natCast]))
    have hsq (a : ℕ) (ha : n = a^2) : n ∈ Q := by
      refine ⟨a, Nat.le_floor (Real.le_sqrt_of_sq_le ?_), ha.symm⟩
      rw [ha, Nat.cast_pow] at hle
      exact hle
    obtain ⟨a,b,e⟩ := (ok_iff n).mp ho
    rcases a.eq_zero_or_pos with rfl|ha
    · exact Or.inr (Or.inr (hsq b (by simpa using e)))
    rcases b.eq_zero_or_pos with rfl|hb
    · exact Or.inr (Or.inr (hsq a (by simpa using e)))
    exact Or.inl ⟨hn1,hlt,a,b,ha,hb,e⟩
  have hQ : Q.ncard ≤ ⌊√x⌋₊ + 1 :=
    (Set.ncard_image_le (finite_Iic _)).trans_eq (Set.ncard_Iic_nat _)
  have hcard := (Set.ncard_le_ncard hs (hf.union (hq.insert _))).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset] at hcard
  have hbound : S.card ≤ (positive x).ncard + (⌊√x⌋₊ + 2) := by
    have := Set.ncard_insert_le ⌊x⌋₊ Q
    omega
  refine (Nat.cast_le (α := ℝ) |>.mpr hbound).trans ?_
  push_cast
  gcongr
  exact Nat.floor_le (sqrt_nonneg x)

private lemma error_limit :
    Tendsto (fun x : ℝ ↦ (√x+2)*√(log x)/x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ (1+2/√x) * √(log x / x)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_sqrt_atTop)).mul
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.sqrt
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hp : 0 < x := by linarith
  rw [Real.sqrt_div (log_pos hx).le]
  field_simp
  <;> ring_nf
  <;> rw [Real.sq_sqrt hp.le]

private lemma positive_limit {c : ℝ} (hc : 0 < c) (h0 : reg 1 = (π : ℂ) * (c : ℂ)^2) :
    Tendsto (fun x ↦ ((positive x).ncard : ℝ) * √(log x) / x) atTop (𝓝 c) := by
  have h := count_limit hc h0
  have hl := h.sub error_limit
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← sub_div, ← sub_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add.mpr (count_sandwich hx.le).2) (sqrt_nonneg _)) hx.le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (count_sandwich hx.le).1 (sqrt_nonneg _)) hx.le

end LR
end

theorem solution:
    ∃ P : ℝ,
      HasProd
        (fun p : Nat.Primes =>
          if (p : ℕ) % 4 = 3 then 1 - 1 / ((p : ℕ) : ℝ) ^ 2 else 1) P ∧
      Filter.Tendsto
        (fun x : ℝ =>
          (Set.ncard {k : ℕ | 0 < k ∧ (k : ℝ) < x ∧
            ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a ^ 2 + b ^ 2} : ℝ)
            * Real.sqrt (Real.log x) / x)
        Filter.atTop (nhds (1 / Real.sqrt (2 * P))) := by
  obtain ⟨P, hprod, hp, he⟩ := LR.product
  exact ⟨P, hprod, LR.positive_limit (by positivity) (LR.reg_at_one hp he)⟩

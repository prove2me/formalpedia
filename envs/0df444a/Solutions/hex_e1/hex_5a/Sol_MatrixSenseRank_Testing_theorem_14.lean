-- Prove2me | solution 1 for MatrixSenseRank.Testing.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:55:54.132676+00:00
-- url     : https://prove2.me/submissions/808747f6-9210-44e2-98ed-481e5330e782

import Mathlib
import Definitions.hex_06.hex_1d.Def_MatrixSenseRank_Testing_Moments
import Definitions.hex_a4.hex_50.Def_MatrixSenseRank_Testing_Experiment

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Nat PowerSeries

namespace MatrixSenseRank.Testing.Dev.Cum

local notation "κ" => cumulantPolynomial

noncomputable def egf (a : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => a n / (n ! : ℝ)

noncomputable def binConv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i)

lemma egf_binConv (a b : ℕ → ℝ) : egf (binConv a b) = egf a * egf b := by
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [egf, PowerSeries.coeff_mk, binConv, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.cast_choose ℝ hi']
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

lemma egf_inj {a b : ℕ → ℝ} (h : egf a = egf b) (n : ℕ) : a n = b n := by
  have := congrArg (PowerSeries.coeff n) h
  simp only [egf, PowerSeries.coeff_mk] at this
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  exact (div_left_inj' hf).mp this

lemma egf_deriv (a : ℕ → ℝ) : PowerSeries.derivative ℝ (egf a) = egf (fun n => a (n + 1)) := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [egf, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have : (n ! : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma recursion (a : ℕ → ℝ) (h0 : a 0 = 1) (n : ℕ) :
    a (n + 1) = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * κ a (i + 1) * a (n - i) := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, h0, cumulantPolynomial,
    Finset.sum_range (fun i => (n.choose i : ℝ) * κ a (i + 1) * a (n - i))]
  push_cast
  ring

lemma egf_rec (a : ℕ → ℝ) (h0 : a 0 = 1) :
    PowerSeries.derivative ℝ (egf a) = egf (fun n => κ a (n + 1)) * egf a := by
  rw [egf_deriv, ← egf_binConv]
  congr 1
  funext n
  exact recursion a h0 n

lemma cum_add (a b : ℕ → ℝ) (ha : a 0 = 1) (hb : b 0 = 1) (j : ℕ) (hj : 1 ≤ j) :
    κ (binConv a b) j = κ a j + κ b j := by
  have hc : binConv a b 0 = 1 := by simp [binConv, ha, hb]
  have h1 := egf_rec _ hc
  rw [egf_binConv, Derivation.leibniz, egf_rec a ha, egf_rec b hb] at h1
  have hsum : egf (fun n => κ a (n + 1) + κ b (n + 1))
      = egf (fun n => κ a (n + 1)) + egf (fun n => κ b (n + 1)) := by
    ext n; simp [egf, add_div]
  have h2 : egf (fun n => κ (binConv a b) (n + 1)) * (egf a * egf b)
      = egf (fun n => κ a (n + 1) + κ b (n + 1)) * (egf a * egf b) := by
    rw [← h1, hsum]
    simp only [smul_eq_mul]
    ring
  have hne : egf a * egf b ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.constantCoeff) h
    rw [map_mul, map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    simp [egf, ha, hb] at this
  have h3 := egf_inj (mul_right_cancel₀ hne h2) (j - 1)
  rwa [Nat.sub_add_cancel hj] at h3

lemma cum_congr (a b : ℕ → ℝ) (n : ℕ) (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    κ a n = κ b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [cumulantPolynomial]
    | succ n =>
      rw [cumulantPolynomial, cumulantPolynomial, h (n + 1) (by omega) le_rfl]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.isLt
      rw [ih (j.val + 1) (by omega) (fun i hi hi' => h i hi (by omega)),
        h (n - j.val) (by omega) (by omega)]

lemma cum_scale (a : ℕ → ℝ) (c : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    κ (fun i => c ^ i * a i) n = c ^ n * κ a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [cumulantPolynomial, cumulantPolynomial, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.isLt
      rw [ih (j.val + 1) (by omega) (by omega)]
      have : c ^ (n + 1) = c ^ (j.val + 1) * c ^ (n - j.val) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring

/-! ### Laws -/

lemma rawMoment_eq (μ : Measure ℝ) (j : ℕ) : rawMoment μ j = ∫ x, x ^ j ∂μ := by
  simp [rawMoment, ProbabilityTheory.moment]

lemma rawMoment_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : rawMoment μ 0 = 1 := by
  simp [rawMoment_eq]

instance prob_sum (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (independentSum μ ν) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

instance prob_scaled (c : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (scaledLaw c μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

lemma finite_sum (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (q : ℕ)
    (hμ : FiniteMoments μ q) (hν : FiniteMoments ν q) :
    FiniteMoments (independentSum μ ν) q ∧
    ∀ n, n ≤ q → rawMoment (independentSum μ ν) n = binConv (rawMoment μ) (rawMoment ν) n := by
  have hterm : ∀ n, n ≤ q → ∀ i ∈ Finset.range (n + 1),
      Integrable (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ (n - i) * (n.choose i : ℝ)) (μ.prod ν) := by
    intro n hn i hi
    have := Finset.mem_range.mp hi
    exact ((hμ i (by omega)).mul_prod (hν (n - i) (by omega))).mul_const _
  have hint : ∀ n, n ≤ q → Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ n) (μ.prod ν) := by
    intro n hn
    simp only [add_pow]
    exact integrable_finsetSum _ (hterm n hn)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun x : ℝ => x ^ n)
      (Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)) := fun n => by fun_prop
  constructor
  · intro n hn
    unfold independentSum
    rw [integrable_map_measure (hmeas n) (by fun_prop)]
    exact hint n hn
  · intro n hn
    rw [rawMoment_eq]
    unfold independentSum
    rw [integral_map (by fun_prop) (hmeas n)]
    simp only [add_pow]
    rw [integral_finsetSum _ (hterm n hn)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_prod_mul (fun x : ℝ => x ^ i) (fun y : ℝ => y ^ (n - i)),
      rawMoment_eq, rawMoment_eq]
    ring

lemma cumulant_sum (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (q : ℕ)
    (hμ : FiniteMoments μ q) (hν : FiniteMoments ν q) (j : ℕ) (hj : 1 ≤ j) (hjq : j ≤ q) :
    cumulant (independentSum μ ν) j = cumulant μ j + cumulant ν j := by
  unfold cumulant
  rw [cum_congr (rawMoment (independentSum μ ν)) (binConv (rawMoment μ) (rawMoment ν)) j
    (fun i _ hi => (finite_sum μ ν q hμ hν).2 i (le_trans hi hjq))]
  exact cum_add _ _ (rawMoment_zero μ) (rawMoment_zero ν) j hj

lemma rawMoment_scaled (c : ℝ) (μ : Measure ℝ) (n : ℕ) :
    rawMoment (scaledLaw c μ) n = c ^ n * rawMoment μ n := by
  rw [rawMoment_eq, rawMoment_eq]
  unfold scaledLaw
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul]

lemma finite_scaled (c : ℝ) (μ : Measure ℝ) (q : ℕ) (h : FiniteMoments μ q) :
    FiniteMoments (scaledLaw c μ) q := by
  intro n hn
  unfold scaledLaw
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have : (fun x : ℝ => x ^ n) ∘ (fun x => c * x) = fun x => c ^ n * x ^ n := by
    funext x; simp [mul_pow]
  rw [this]
  exact (h n hn).const_mul _

lemma cumulant_scaled (c : ℝ) (μ : Measure ℝ) (j : ℕ) (hj : 1 ≤ j) :
    cumulant (scaledLaw c μ) j = c ^ j * cumulant μ j := by
  unfold cumulant
  rw [show rawMoment (scaledLaw c μ) = fun i => c ^ i * rawMoment μ i from
    funext (rawMoment_scaled c μ)]
  exact cum_scale _ c j hj

end MatrixSenseRank.Testing.Dev.Cum
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Nat

namespace MatrixSenseRank.Testing.Dev.Bounds

open MatrixSenseRank.Testing.Dev.Cum

local notation "κ" => cumulantPolynomial

lemma sum_choose_pow (n : ℕ) (x y : ℝ) :
    ∑ j ∈ Finset.range n, (n.choose j : ℝ) * x ^ j * y ^ (n - j) = (x + y) ^ n - x ^ n := by
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  rw [add_sub_cancel_right]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma cum_le_unit (a : ℕ → ℝ) (N : ℕ) (ha : ∀ i, 1 ≤ i → i ≤ N → |a i| ≤ 1) :
    ∀ n, 1 ≤ n → n ≤ N → |κ a n| ≤ (n : ℝ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmN
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [cumulantPolynomial]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsum : |∑ j : Fin n, (n.choose j.val : ℝ) * κ a (j.val + 1) * a (n - j.val)|
        ≤ (n : ℝ) * (((n : ℝ) + 1) ^ n) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h1 : ∀ j : Fin n, |(n.choose j.val : ℝ) * κ a (j.val + 1) * a (n - j.val)|
          ≤ (n : ℝ) * ((n.choose j.val : ℝ) * (n : ℝ) ^ j.val * 1 ^ (n - j.val)) := by
        intro j
        have hj := j.isLt
        have hk := ih (j.val + 1) (by omega) (by omega) (by omega)
        have hA := ha (n - j.val) (by omega) (by omega)
        have hjn : ((j.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
        have h2 : ((j.val + 1 : ℕ) : ℝ) ^ (j.val + 1) ≤ (n : ℝ) * (n : ℝ) ^ j.val := by
          rw [← pow_succ']
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hjn _
        rw [abs_mul, abs_mul, Nat.abs_cast, one_pow, mul_one]
        calc (n.choose j.val : ℝ) * |κ a (j.val + 1)| * |a (n - j.val)|
            ≤ (n.choose j.val : ℝ) * ((n : ℝ) * (n : ℝ) ^ j.val) * 1 := by
              gcongr
              exact le_trans hk h2
          _ = _ := by ring
      refine le_trans (Finset.sum_le_sum fun j _ => h1 j) ?_
      rw [← Finset.mul_sum,
        ← Finset.sum_range (fun j => (n.choose j : ℝ) * (n : ℝ) ^ j * 1 ^ (n - j)),
        sum_choose_pow]
      gcongr
      exact sub_le_self _ (by positivity)
    have h3 := ha (n + 1) (by omega) hmN
    refine le_trans (abs_sub _ _) (le_trans (add_le_add h3 hsum) ?_)
    push_cast
    have h4 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ n := one_le_pow₀ (by linarith)
    rw [pow_succ]
    nlinarith

lemma cum_le (a : ℕ → ℝ) (N : ℕ) (B : ℝ) (hB : 0 < B)
    (ha : ∀ i, 1 ≤ i → i ≤ N → |a i| ≤ B ^ i) (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
    |κ a n| ≤ ((n : ℝ) * B) ^ n := by
  set b : ℕ → ℝ := fun i => a i / B ^ i with hb
  have hab : a = fun i => B ^ i * b i := by
    funext i; simp only [hb]; field_simp
  have h1 : ∀ i, 1 ≤ i → i ≤ N → |b i| ≤ 1 := by
    intro i hi hiN
    simp only [hb]
    rw [abs_div, abs_of_pos (pow_pos hB i), div_le_one (pow_pos hB i)]
    exact ha i hi hiN
  rw [hab, cum_scale _ _ _ hn, abs_mul, abs_of_pos (pow_pos hB n), mul_pow, mul_comm ((n:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (cum_le_unit b N h1 n hn hnN) (pow_pos hB n).le

lemma cum_perturb (a b : ℕ → ℝ) (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : ∀ i, 1 ≤ i → i ≤ N → |a i| ≤ 1) (hb : ∀ i, 1 ≤ i → i ≤ N → |b i| ≤ 1)
    (hab : ∀ i, 1 ≤ i → i ≤ N → |a i - b i| ≤ δ) :
    ∀ n, 1 ≤ n → n ≤ N → |κ a n - κ b n| ≤ δ * (4 * (n : ℝ)) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmN
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [cumulantPolynomial, cumulantPolynomial]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsum : |∑ j : Fin n, ((n.choose j.val : ℝ) * κ a (j.val + 1) * a (n - j.val)
          - (n.choose j.val : ℝ) * κ b (j.val + 1) * b (n - j.val))|
        ≤ δ * (n : ℝ) * (4 * (4 * (n : ℝ) + 1) ^ n + ((n : ℝ) + 1) ^ n) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h1 : ∀ j : Fin n, |(n.choose j.val : ℝ) * κ a (j.val + 1) * a (n - j.val)
            - (n.choose j.val : ℝ) * κ b (j.val + 1) * b (n - j.val)|
          ≤ δ * (n : ℝ) * (4 * ((n.choose j.val : ℝ) * (4 * (n : ℝ)) ^ j.val * 1 ^ (n - j.val))
              + (n.choose j.val : ℝ) * (n : ℝ) ^ j.val * 1 ^ (n - j.val)) := by
        intro j
        have hj := j.isLt
        have hd := ih (j.val + 1) (by omega) (by omega) (by omega)
        have hk := cum_le_unit a N ha (j.val + 1) (by omega) (by omega)
        have hB := hb (n - j.val) (by omega) (by omega)
        have hD := hab (n - j.val) (by omega) (by omega)
        have hjn : ((j.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
        have h2 : ((j.val + 1 : ℕ) : ℝ) ^ (j.val + 1) ≤ (n : ℝ) * (n : ℝ) ^ j.val := by
          rw [← pow_succ']
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hjn _
        have h3 : (4 * ((j.val + 1 : ℕ) : ℝ)) ^ (j.val + 1)
            ≤ 4 * (n : ℝ) * (4 * (n : ℝ)) ^ j.val := by
          rw [← pow_succ']
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
        have e : (n.choose j.val : ℝ) * κ a (j.val + 1) * a (n - j.val)
              - (n.choose j.val : ℝ) * κ b (j.val + 1) * b (n - j.val)
            = (n.choose j.val : ℝ) * ((κ a (j.val + 1) - κ b (j.val + 1)) * b (n - j.val)
              + κ a (j.val + 1) * (a (n - j.val) - b (n - j.val))) := by ring
        rw [e, abs_mul, Nat.abs_cast]
        have h4 : |(κ a (j.val + 1) - κ b (j.val + 1)) * b (n - j.val)
              + κ a (j.val + 1) * (a (n - j.val) - b (n - j.val))|
            ≤ δ * (4 * (n : ℝ) * (4 * (n : ℝ)) ^ j.val) * 1 + ((n : ℝ) * (n : ℝ) ^ j.val) * δ := by
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul (le_trans hd (mul_le_mul_of_nonneg_left h3 hδ)) hB (abs_nonneg _)
              (by positivity)
          · rw [abs_mul]
            exact mul_le_mul (le_trans hk h2) hD (abs_nonneg _) (by positivity)
        refine le_trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)) (le_of_eq ?_)
        simp only [one_pow]
        ring
      refine le_trans (Finset.sum_le_sum fun j _ => h1 j) ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_range (fun j => (n.choose j : ℝ) * (4 * (n : ℝ)) ^ j * 1 ^ (n - j)),
        ← Finset.sum_range (fun j => (n.choose j : ℝ) * (n : ℝ) ^ j * 1 ^ (n - j)),
        sum_choose_pow, sum_choose_pow]
      gcongr
      · exact sub_le_self _ (by positivity)
      · exact sub_le_self _ (by positivity)
    have h5 := hab (n + 1) (by omega) hmN
    have e : ∀ x y z w : ℝ, (x - y) - (z - w) = (x - z) - (y - w) := by intros; ring
    rw [e, ← Finset.sum_sub_distrib]
    refine le_trans (abs_sub _ _) (le_trans (add_le_add h5 hsum) ?_)
    have key : 1 + (n : ℝ) * (4 * (4 * (n : ℝ) + 1) ^ n + ((n : ℝ) + 1) ^ n)
        ≤ (4 * ((n : ℝ) + 1)) ^ (n + 1) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; norm_num
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        set X := (4 * (n : ℝ) + 1) ^ n with hX
        have hX1 : 1 ≤ X := one_le_pow₀ (by linarith)
        have hY : ((n : ℝ) + 1) ^ n ≤ X := pow_le_pow_left₀ (by positivity) (by linarith) _
        have hZ : X * (8 / 5) ≤ (4 * ((n : ℝ) + 1)) ^ n := by
          have hb : 1 + (n : ℝ) * (3 / (4 * (n : ℝ) + 1)) ≤ (1 + 3 / (4 * (n : ℝ) + 1)) ^ n :=
            one_add_mul_le_pow (le_trans (by norm_num) (by positivity :
              (0:ℝ) ≤ 3 / (4 * (n : ℝ) + 1))) n
          have hc : (8 / 5 : ℝ) ≤ 1 + (n : ℝ) * (3 / (4 * (n : ℝ) + 1)) := by
            have : (3 / 5 : ℝ) ≤ (n : ℝ) * (3 / (4 * (n : ℝ) + 1)) := by
              rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
            linarith
          have he : (4 * ((n : ℝ) + 1)) ^ n = X * (1 + 3 / (4 * (n : ℝ) + 1)) ^ n := by
            rw [hX, ← mul_pow]
            congr 1
            field_simp
            ring
          rw [he]
          exact mul_le_mul_of_nonneg_left (le_trans hc hb) (by positivity)
        rw [pow_succ]
        have h6 : X * (8 / 5) * (4 * ((n : ℝ) + 1))
            ≤ (4 * ((n : ℝ) + 1)) ^ n * (4 * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hZ (by positivity)
        have h7 : (n : ℝ) * (4 * X + ((n : ℝ) + 1) ^ n) ≤ (n : ℝ) * (5 * X) :=
          mul_le_mul_of_nonneg_left (by linarith) hn0
        have h8 : 0 ≤ (n : ℝ) * X := by positivity
        nlinarith
    push_cast
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left key hδ)
    ring

lemma mom_le (a : ℕ → ℝ) (h0 : a 0 = 1) (N : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hk : ∀ j, 1 ≤ j → j ≤ N → |κ a j| ≤ ((j : ℝ) * β) ^ j) :
    ∀ n, n ≤ N → |a n| ≤ ((n : ℝ) ^ 2 * β) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ m ih =>
    intro hmN
    cases m with
    | zero => simp [h0]
    | succ n =>
      rw [recursion a h0 n]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h1 : ∀ j ∈ Finset.range (n + 1), |(n.choose j : ℝ) * κ a (j + 1) * a (n - j)|
          ≤ (((n : ℝ) + 1) * β ^ (n + 1)) *
            ((n.choose j : ℝ) * ((n : ℝ) + 1) ^ j * ((n : ℝ) * ((n : ℝ) + 1)) ^ (n - j)) := by
        intro j hj
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hA := ih (n - j) (by omega) (by omega)
        have hK := hk (j + 1) (by omega) (by omega)
        have h2 : (((j + 1 : ℕ) : ℝ) * β) ^ (j + 1)
            ≤ (((n : ℝ) + 1) * β) ^ (j + 1) := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hβ) _
          exact_mod_cast Nat.succ_le_succ hj'
        have h3 : (((n - j : ℕ) : ℝ) ^ 2 * β) ^ (n - j)
            ≤ ((n : ℝ) * ((n : ℝ) + 1) * β) ^ (n - j) := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hβ) _
          rw [sq]
          have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
          exact mul_le_mul this (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [abs_mul, abs_mul, Nat.abs_cast]
        calc (n.choose j : ℝ) * |κ a (j + 1)| * |a (n - j)|
            ≤ (n.choose j : ℝ) * (((n : ℝ) + 1) * β) ^ (j + 1)
                * ((n : ℝ) * ((n : ℝ) + 1) * β) ^ (n - j) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hK h2) (Nat.cast_nonneg _))
                (le_trans hA h3) (abs_nonneg _) (by positivity)
          _ = _ := by
              have : β ^ (n + 1) = β ^ (j + 1) * β ^ (n - j) := by
                rw [← pow_add]; congr 1; omega
              rw [this, mul_pow ((n : ℝ) * ((n : ℝ) + 1)), mul_pow ((n : ℝ) + 1) β,
                pow_succ ((n : ℝ) + 1) j]
              ring
      refine le_trans (Finset.sum_le_sum h1) ?_
      rw [← Finset.mul_sum]
      have h4 : ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ((n : ℝ) + 1) ^ j * ((n : ℝ) * ((n : ℝ) + 1)) ^ (n - j)
          = (((n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) + 1)) ^ n := by
        rw [add_pow]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h4]
      have h5 : ((n : ℝ) + 1) + (n : ℝ) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ 2 := by ring
      rw [h5]
      push_cast
      have h6 : (((n : ℝ) + 1) ^ 2 * β) ^ (n + 1)
          = (((n : ℝ) + 1) * β ^ (n + 1) * (((n : ℝ) + 1) ^ 2) ^ n) * ((n : ℝ) + 1) := by
        rw [mul_pow, pow_succ (((n : ℝ) + 1) ^ 2) n]
        ring
      rw [h6]
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n))

lemma lyap (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) (hN : Even N)
    (hf : FiniteMoments μ N) (B : ℝ) (hB : 0 < B) (hM : rawMoment μ N ≤ B ^ N)
    (r : ℕ) (hr : 1 ≤ r) (hrN : r ≤ N) : |rawMoment μ r| ≤ (2 * B) ^ r := by
  have hpt : ∀ x : ℝ, |x ^ r| ≤ B ^ r * (1 + x ^ N / B ^ N) := by
    intro x
    have h1 : |x / B| ^ r ≤ 1 + |x / B| ^ N := by
      rcases le_total (|x / B|) 1 with h | h
      · have := pow_le_one₀ (n := r) (abs_nonneg (x / B)) h
        have : 0 ≤ |x / B| ^ N := by positivity
        linarith
      · have := pow_le_pow_right₀ h hrN
        linarith
    have h2 : |x / B| ^ N = x ^ N / B ^ N := by rw [hN.pow_abs, div_pow]
    have h3 : |x ^ r| = B ^ r * |x / B| ^ r := by
      rw [abs_div, abs_of_pos hB, div_pow, abs_pow]; field_simp
    rw [h3, ← h2]
    exact mul_le_mul_of_nonneg_left h1 (pow_pos hB r).le
  have hint : Integrable (fun x : ℝ => B ^ r * (1 + x ^ N / B ^ N)) μ :=
    ((integrable_const 1).add ((hf N le_rfl).div_const _)).const_mul _
  have h4 : |rawMoment μ r| ≤ ∫ x, B ^ r * (1 + x ^ N / B ^ N) ∂μ := by
    rw [rawMoment_eq]
    refine le_trans abs_integral_le_integral_abs ?_
    exact integral_mono (hf r hrN).abs hint hpt
  have h5 : ∫ x, B ^ r * (1 + x ^ N / B ^ N) ∂μ = B ^ r * (1 + rawMoment μ N / B ^ N) := by
    rw [integral_const_mul, integral_add (integrable_const _) ((hf N le_rfl).div_const _),
      integral_div, rawMoment_eq]
    simp
  have h6 : rawMoment μ N / B ^ N ≤ 1 := (div_le_one (pow_pos hB N)).mpr hM
  rw [h5] at h4
  refine le_trans h4 ?_
  rw [mul_pow, mul_comm ((2:ℝ) ^ r)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos hB r).le
  have : (2:ℝ) ^ 1 ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
  rw [pow_one] at this
  linarith

end MatrixSenseRank.Testing.Dev.Bounds
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Nat ENNReal

namespace MatrixSenseRank.Testing.Dev.Thm14

open MatrixSenseRank.Testing.Dev.Cum MatrixSenseRank.Testing.Dev.Bounds

local notation "κ" => cumulantPolynomial

/-! ### The law of the labels -/

lemma cum_zero_seq (a : ℕ → ℝ) (ha : ∀ i, 1 ≤ i → a i = 0) (j : ℕ) (hj : 1 ≤ j) : κ a j = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [cumulantPolynomial, ha _ (by omega), zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := i.isLt
  rw [ha (n - i.val) (by omega), mul_zero]

instance coord_prob (D : Measure ℝ) [IsProbabilityMeasure D] (n : ℕ) :
    IsProbabilityMeasure (coordinateLaw D n) := by
  unfold coordinateLaw; infer_instance

lemma linsum (D : Measure ℝ) [IsProbabilityMeasure D] (q : ℕ) (hD : FiniteMoments D q)
    {n : ℕ} (w : Fin n → ℝ) (s : Finset (Fin n)) :
    FiniteMoments (Measure.map (fun x : Fin n → ℝ => ∑ i ∈ s, w i * x i) (coordinateLaw D n)) q ∧
    ∀ j, 1 ≤ j → j ≤ q →
      cumulant (Measure.map (fun x : Fin n → ℝ => ∑ i ∈ s, w i * x i) (coordinateLaw D n)) j
        = (∑ i ∈ s, w i ^ j) * cumulant D j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : Measure.map (fun x : Fin n → ℝ => ∑ i ∈ (∅ : Finset (Fin n)), w i * x i)
        (coordinateLaw D n) = Measure.dirac 0 := by
      simp only [Finset.sum_empty]
      rw [Measure.map_const, measure_univ, one_smul]
    rw [e]
    constructor
    · intro j _
      exact integrable_dirac (by finiteness)
    · intro j hj _
      rw [Finset.sum_empty, zero_mul]
      refine cum_zero_seq _ (fun i hi => ?_) j hj
      rw [rawMoment_eq, integral_dirac, zero_pow (by omega)]
  | insert a s ha ih =>
    have hind : IndepFun (fun x : Fin n → ℝ => w a * x a)
        (fun x : Fin n → ℝ => ∑ i ∈ s, w i * x i) (coordinateLaw D n) := by
      have h : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => w i * x i) (coordinateLaw D n) :=
        iIndepFun_pi (X := fun (i : Fin n) (t : ℝ) => w i * t) (fun i => by fun_prop)
      have := h.indepFun_finsetSum_of_notMem (fun i => by fun_prop) ha
      have e : (∑ j ∈ s, fun x : Fin n → ℝ => w j * x j)
          = fun x : Fin n → ℝ => ∑ i ∈ s, w i * x i := by
        funext x; simp
      rw [e] at this
      exact this.symm
    have h1 : Measure.map (fun x : Fin n → ℝ => w a * x a) (coordinateLaw D n)
        = scaledLaw (w a) D := by
      have hmp : Measure.map (Function.eval a) (coordinateLaw D n) = D :=
        (measurePreserving_eval (fun _ : Fin n => D) a).map_eq
      unfold scaledLaw
      conv_rhs => rw [← hmp]
      rw [Measure.map_map (measurable_const_mul (w a)) (measurable_pi_apply a)]
      rfl
    have e : Measure.map (fun x : Fin n → ℝ => ∑ i ∈ insert a s, w i * x i) (coordinateLaw D n)
        = independentSum (scaledLaw (w a) D)
          (Measure.map (fun x : Fin n → ℝ => ∑ i ∈ s, w i * x i) (coordinateLaw D n)) := by
      rw [← h1]
      unfold independentSum
      have m1 : Measurable (fun x : Fin n → ℝ => w a * x a) :=
        measurable_const.mul (measurable_pi_apply a)
      have m2 : Measurable (fun x : Fin n → ℝ => ∑ i ∈ s, w i * x i) :=
        Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
      rw [← (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).mp hind,
        Measure.map_map (by fun_prop) (m1.prodMk m2)]
      congr 1
      funext x
      simp [Finset.sum_insert ha]
    rw [e]
    have : IsProbabilityMeasure
        (Measure.map (fun x : Fin n → ℝ => ∑ i ∈ s, w i * x i) (coordinateLaw D n)) :=
      Measure.isProbabilityMeasure_map (Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (measurable_pi_apply i)).aemeasurable
    have hs := finite_scaled (w a) D q hD
    constructor
    · exact (finite_sum _ _ q hs ih.1).1
    · intro j hj hjq
      rw [cumulant_sum _ _ q hs ih.1 j hj hjq, cumulant_scaled _ _ _ hj, ih.2 j hj hjq,
        Finset.sum_insert ha]
      ring

instance label_prob (D η : Measure ℝ) [IsProbabilityMeasure D] [IsProbabilityMeasure η]
    {n : ℕ} (w : Fin n → ℝ) : IsProbabilityMeasure (labelLaw D η w) := by
  unfold labelLaw
  exact Measure.isProbabilityMeasure_map (by unfold linearLabel; fun_prop)

lemma label (D η : Measure ℝ) [IsProbabilityMeasure D] [IsProbabilityMeasure η] (q : ℕ)
    (hD : FiniteMoments D q) (hη : FiniteMoments η q) {n : ℕ} (w : Fin n → ℝ) :
    FiniteMoments (labelLaw D η w) q ∧
    ∀ j, 1 ≤ j → j ≤ q →
      cumulant (labelLaw D η w) j = (∑ i, w i ^ j) * cumulant D j + cumulant η j := by
  have hf : Measurable (fun x : Fin n → ℝ => ∑ i, w i * x i) := by fun_prop
  have : IsProbabilityMeasure
      (Measure.map (fun x : Fin n → ℝ => ∑ i, w i * x i) (coordinateLaw D n)) :=
    Measure.isProbabilityMeasure_map hf.aemeasurable
  have e : labelLaw D η w = independentSum
      (Measure.map (fun x : Fin n → ℝ => ∑ i, w i * x i) (coordinateLaw D n)) η := by
    unfold independentSum labelLaw
    conv_rhs => arg 2; arg 2; rw [← Measure.map_id (μ := η)]
    rw [Measure.map_prod_map _ _ hf measurable_id,
      Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]
    rfl
  have h := linsum D q hD w Finset.univ
  rw [e]
  refine ⟨(finite_sum _ _ q h.1 hη).1, fun j hj hjq => ?_⟩
  rw [cumulant_sum _ _ q h.1 hη j hj hjq, h.2 j hj hjq]

/-! ### Elementary symmetric polynomials and Newton's recursion -/

variable {n : ℕ}

def esym (z : Fin n → ℝ) (j : ℕ) : ℝ := ∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, z i

noncomputable def newt (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => (∑ i : Fin (m + 1), (-1 : ℝ) ^ i.val * newt p (m - i.val) * p (i.val + 1)) / (m + 1)
termination_by m => m

lemma newt_succ (p : ℕ → ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * newt p (m + 1)
      = ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * newt p (m - i) * p (i + 1) := by
  rw [newt, Finset.sum_range (fun i => (-1 : ℝ) ^ i * newt p (m - i) * p (i + 1))]
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma esym_newton (z : Fin n → ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * esym z (m + 1)
      = ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * esym z (m - i) * ∑ t, z t ^ (i + 1) := by
  have he : ∀ j, MvPolynomial.aeval z (MvPolynomial.esymm (Fin n) ℝ j) = esym z j := by
    intro j
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]
    rfl
  have hp : ∀ j, MvPolynomial.aeval z (MvPolynomial.psum (Fin n) ℝ j) = ∑ t, z t ^ j := by
    intro j; simp [MvPolynomial.psum]
  have h := congrArg (MvPolynomial.aeval z) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ (m + 1))
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, he, hp] at h
  push_cast at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_bij' (fun a _ => m - a.1) (fun i _ => (m - i, i + 1)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
    simp only [Finset.mem_range]; omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
    ext <;> simp only <;> omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only; omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
    have h1 : m - (m - a.1) = a.1 := by omega
    have h2 : m - a.1 + 1 = a.2 := by omega
    rw [h1, h2]
    have hs : (-1 : ℝ) ^ (m + 1 + 1) * (-1) ^ a.1 = (-1) ^ (m - a.1) := by
      rw [← pow_add]
      have : m + 1 + 1 + a.1 = (m - a.1) + 2 * (a.1 + 1) := by omega
      rw [this, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [← hs]
    ring

lemma newt_psum (z : Fin n → ℝ) (m : ℕ) : newt (fun i => ∑ t, z t ^ i) m = esym z m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [newt, esym]
    | succ m =>
      have h1 := newt_succ (fun i => ∑ t, z t ^ i) m
      have h2 := esym_newton z m
      have h3 : ∑ i ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ i * newt (fun i => ∑ t, z t ^ i) (m - i) * ∑ t, z t ^ (i + 1)
          = ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * esym z (m - i) * ∑ t, z t ^ (i + 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih (m - i) (by omega)]
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      exact mul_left_cancel₀ this (h1.trans (h3.trans h2.symm))

lemma newt_scale (p : ℕ → ℝ) (c : ℝ) (m : ℕ) :
    newt (fun i => c ^ i * p i) m = c ^ m * newt p m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [newt]
    | succ m =>
      rw [newt, newt, mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have := i.isLt
      rw [ih (m - i.val) (by omega)]
      have : c ^ (m + 1) = c ^ (m - i.val) * c ^ (i.val + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring

lemma newt_le (p : ℕ → ℝ) (N : ℕ) (hp : ∀ i, 1 ≤ i → i ≤ N → |p i| ≤ 1) :
    ∀ m, m ≤ N → |newt p m| ≤ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    cases m with
    | zero => simp [newt]
    | succ m =>
      have h1 := newt_succ p m
      have h2 : |∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * newt p (m - i) * p (i + 1)|
          ≤ ∑ _i ∈ Finset.range (m + 1), (1 : ℝ) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
        have := Finset.mem_range.mp hi
        rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul]
        exact mul_le_one₀ (ih _ (by omega) (by omega)) (abs_nonneg _) (hp _ (by omega) (by omega))
      rw [← h1] at h2
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
      push_cast at h2
      have hm1 : (0 : ℝ) < m + 1 := by positivity
      rw [abs_mul, abs_of_pos hm1] at h2
      exact le_of_mul_le_mul_left (by simpa using h2) hm1

lemma newt_perturb (p q : ℕ → ℝ) (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hp : ∀ i, 1 ≤ i → i ≤ N → |p i| ≤ 1) (hq : ∀ i, 1 ≤ i → i ≤ N → |q i| ≤ 2)
    (hpq : ∀ i, 1 ≤ i → i ≤ N → |p i - q i| ≤ δ) :
    ∀ m, m ≤ N → |newt p m - newt q m| ≤ 3 ^ m * δ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    cases m with
    | zero => simp [newt, hδ]
    | succ m =>
      have h1 := newt_succ p m
      have h2 := newt_succ q m
      have h3 : |∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * newt p (m - i) * p (i + 1)
            - ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * newt q (m - i) * q (i + 1)|
          ≤ ∑ _i ∈ Finset.range (m + 1), (3 ^ (m + 1) * δ) := by
        rw [← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
        have := Finset.mem_range.mp hi
        have e : (-1 : ℝ) ^ i * newt p (m - i) * p (i + 1)
              - (-1 : ℝ) ^ i * newt q (m - i) * q (i + 1)
            = (-1 : ℝ) ^ i * ((newt p (m - i) - newt q (m - i)) * q (i + 1)
              + newt p (m - i) * (p (i + 1) - q (i + 1))) := by ring
        rw [e, abs_mul, abs_neg_one_pow, one_mul]
        refine le_trans (abs_add_le _ _) ?_
        have hA : |(newt p (m - i) - newt q (m - i)) * q (i + 1)| ≤ (3 ^ m * δ) * 2 := by
          rw [abs_mul]
          refine mul_le_mul (le_trans (ih _ (by omega) (by omega)) ?_)
            (hq _ (by omega) (by omega)) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) hδ
        have hB : |newt p (m - i) * (p (i + 1) - q (i + 1))| ≤ 1 * δ := by
          rw [abs_mul]
          exact mul_le_mul (newt_le p N hp _ (by omega)) (hpq _ (by omega) (by omega))
            (abs_nonneg _) zero_le_one
        refine le_trans (add_le_add hA hB) ?_
        have : δ ≤ 3 ^ m * δ := le_mul_of_one_le_left hδ (one_le_pow₀ (by norm_num))
        rw [pow_succ]; linarith
      rw [← h1, ← h2, ← mul_sub] at h3
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
      push_cast at h3
      have hm1 : (0 : ℝ) < m + 1 := by positivity
      rw [abs_mul, abs_of_pos hm1] at h3
      exact le_of_mul_le_mul_left h3 hm1

lemma esym_step (z : Fin n → ℝ) (j : ℕ) :
    ((j : ℝ) + 1) * esym z (j + 1)
      = ∑ s ∈ Finset.univ.powersetCard j, (∏ i ∈ s, z i) * ∑ i ∈ Finset.univ \ s, z i := by
  classical
  have h1 : ((j : ℝ) + 1) * esym z (j + 1)
      = ∑ t ∈ Finset.univ.powersetCard (j + 1), ∑ _i ∈ t, ∏ l ∈ t, z l := by
    rw [esym, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp ht).2, nsmul_eq_mul]
    push_cast; ring
  rw [h1]
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨a.1.erase a.2, a.2⟩) (fun b _ => ⟨insert b.2 b.1, b.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.subset_univ, Finset.notMem_erase, not_false_eq_true, and_true]
    rw [Finset.card_erase_of_mem h.2, h.1.2]; omega
  · rintro ⟨s, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_insert_self, and_true]
    rw [Finset.card_insert_of_notMem h.2, h.1.2]
  · rintro ⟨t, i⟩ h
    simp only [Finset.mem_sigma] at h
    simp only [Finset.insert_erase h.2]
  · rintro ⟨s, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at h
    simp only [Finset.erase_insert h.2.2]
  · rintro ⟨t, i⟩ h
    simp only [Finset.mem_sigma] at h
    exact (Finset.prod_erase_mul t z h.2).symm

lemma esym_lower (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) (k : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ U : Finset (Fin n), U.card ≤ k → δ ≤ ∑ i ∈ Finset.univ \ U, z i) :
    ∀ j, j ≤ k + 1 → δ ^ j ≤ (j ! : ℝ) * esym z j := by
  intro j
  induction j with
  | zero => intro _; simp [esym]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 : esym z j * δ ≤ ((j : ℝ) + 1) * esym z (j + 1) := by
      rw [esym_step, esym, Finset.sum_mul]
      refine Finset.sum_le_sum fun s hs => ?_
      refine mul_le_mul_of_nonneg_left (h s ?_) (Finset.prod_nonneg fun i _ => hz i)
      rw [(Finset.mem_powersetCard.mp hs).2]; omega
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    calc δ ^ j * δ ≤ ((j ! : ℝ) * esym z j) * δ := mul_le_mul_of_nonneg_right h1 hδ
      _ = (j ! : ℝ) * (esym z j * δ) := by ring
      _ ≤ (j ! : ℝ) * (((j : ℝ) + 1) * esym z (j + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

lemma pow_sum_le (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) (j : ℕ) (hj : 1 ≤ j) :
    ∑ i, z i ^ j ≤ (∑ i, z i) ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz i)
    (Finset.single_le_sum (fun i _ => hz i) (Finset.mem_univ i)) m) (hz i)

/-! ### Sampling -/

noncomputable def mhat {T : ℕ} (s : Fin T → ℝ) (r : ℕ) : ℝ := (∑ t, s t ^ r) / T

lemma cheb (μ : Measure ℝ) [IsProbabilityMeasure μ] (T r : ℕ) (hT : 0 < T)
    (h2 : Integrable (fun x : ℝ => x ^ (2 * r)) μ)
    (c : ℝ) (hc : 0 < c) :
    (Measure.pi (fun _ : Fin T => μ)).real {s | c ≤ |mhat s r - rawMoment μ r|}
      ≤ rawMoment μ (2 * r) / ((T : ℝ) * c ^ 2) := by
  set P := Measure.pi (fun _ : Fin T => μ) with hP
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hX : MemLp (fun x : ℝ => x ^ r) 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    simp only [← pow_mul, mul_comm r 2]
    exact h2
  have hXt : ∀ t : Fin T, MemLp (fun s : Fin T → ℝ => s t ^ r) 2 P := fun t =>
    hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin T => μ) t)
  have hsum : MemLp (fun s : Fin T → ℝ => ∑ t, s t ^ r) 2 P :=
    memLp_finsetSum _ fun t _ => hXt t
  have hY : MemLp (fun s : Fin T → ℝ => mhat s r) 2 P := by
    have : (fun s : Fin T → ℝ => mhat s r) = fun s => (T : ℝ)⁻¹ * ∑ t, s t ^ r := by
      funext s; unfold mhat; ring
    rw [this]
    exact hsum.const_mul _
  have hE : ∫ s, mhat s r ∂P = rawMoment μ r := by
    unfold mhat
    rw [integral_div, integral_finsetSum _ (fun t _ => (hXt t).integrable one_le_two)]
    have : ∀ t : Fin T, ∫ s, s t ^ r ∂P = rawMoment μ r := by
      intro t
      rw [rawMoment_eq]
      exact integral_comp_eval (μ := fun _ : Fin T => μ) (i := t) (f := fun x : ℝ => x ^ r)
        (by fun_prop)
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hV : variance (fun s : Fin T → ℝ => mhat s r) P ≤ rawMoment μ (2 * r) / T := by
    have e : (fun s : Fin T → ℝ => mhat s r)
        = fun s => (T : ℝ)⁻¹ * (∑ t : Fin T, fun s : Fin T → ℝ => s t ^ r) s := by
      funext s; rw [Finset.sum_apply]; unfold mhat; ring
    have hv : variance (∑ t : Fin T, fun s : Fin T → ℝ => s t ^ r) P
        = ∑ _t : Fin T, variance (fun x : ℝ => x ^ r) μ :=
      variance_sum_pi (μ := fun _ : Fin T => μ) (X := fun _ x => x ^ r) (fun _ => hX)
    rw [e, variance_const_mul, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hle : variance (fun x : ℝ => x ^ r) μ ≤ rawMoment μ (2 * r) := by
      refine le_trans (variance_le_expectation_sq (by fun_prop)) (le_of_eq ?_)
      rw [rawMoment_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.pow_apply, ← pow_mul, mul_comm r 2]
    have : ((T : ℝ)⁻¹) ^ 2 * ((T : ℝ) * variance (fun x : ℝ => x ^ r) μ)
        = variance (fun x : ℝ => x ^ r) μ / T := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hle hTr.le
  have h := meas_ge_le_variance_div_sq hY hc
  rw [hE] at h
  have hnn : 0 ≤ variance (fun s : Fin T → ℝ => mhat s r) P / c ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have h' := ENNReal.toReal_le_of_le_ofReal hnn h
  refine le_trans h' ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right hV (sq_nonneg _)

/-! ### Deterministic tests -/

noncomputable def detTest {T : ℕ} (g : (Fin T → ℝ) → Bool) (hg : Measurable g) :
    StatisticalTest ℝ T :=
  ⟨Kernel.deterministic g hg, by infer_instance⟩

lemma accept_det {T : ℕ} (g : (Fin T → ℝ) → Bool) (hg : Measurable g)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    acceptance (detTest g hg) μ = (Measure.pi (fun _ : Fin T => μ)).real {s | g s = true} := by
  classical
  have h : ∀ s, (detTest g hg).accept s
      = Set.indicator {s | g s = true} (fun _ => (1 : ℝ)) s := by
    intro s
    unfold StatisticalTest.accept detTest
    simp only [Kernel.deterministic_apply]
    rw [Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    by_cases hs : g s = true
    · rw [Set.indicator_of_mem (by simpa using hs),
        Set.indicator_of_mem (show s ∈ {s | g s = true} from hs)]
      simp
    · rw [Set.indicator_of_notMem (by simpa using hs),
        Set.indicator_of_notMem (show s ∉ {s | g s = true} from hs)]
      simp
  unfold acceptance
  simp only [h]
  exact integral_indicator_one (hg (MeasurableSet.singleton true))

lemma meas_cum {T : ℕ} (j : ℕ) : Measurable (fun s : Fin T → ℝ => κ (mhat s) j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hm : ∀ r, Measurable (fun s : Fin T → ℝ => mhat s r) := by
      intro r; unfold mhat; fun_prop
    cases j with
    | zero => simp only [show ∀ a, κ a 0 = 0 from fun a => by rw [cumulantPolynomial]]
              exact measurable_const
    | succ j =>
      have e : (fun s : Fin T → ℝ => κ (mhat s) (j + 1)) = fun s => mhat s (j + 1)
          - ∑ i : Fin j, (j.choose i.val : ℝ) * κ (mhat s) (i.val + 1) * mhat s (j - i.val) := by
        funext s; rw [cumulantPolynomial]
      rw [e]
      refine (hm _).sub (Finset.measurable_sum _ fun i _ => ?_)
      have := i.isLt
      exact (measurable_const.mul (ih _ (by omega))).mul (hm _)

lemma meas_newt {α : Type*} [MeasurableSpace α] (p : α → ℕ → ℝ)
    (hp : ∀ i, Measurable (fun a => p a i)) (m : ℕ) : Measurable (fun a => newt (p a) m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp only [newt]; exact measurable_const
    | succ m =>
      simp only [newt]
      refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
      have := i.isLt
      exact (measurable_const.mul (ih _ (by omega))).mul (hp _)

/-! ### Absolute constants -/

noncomputable def c0 : ℝ := 9 * 16 * 2048 ^ 4 * 4 ^ 4

noncomputable def cA : ℝ := c0 * Real.exp 1 ^ 14

noncomputable def cB : ℝ := 8 * Real.exp cA

noncomputable def aConst : ℝ := 40 * cB ^ 2

lemma c0_pos : 0 < c0 := by unfold c0; positivity

lemma aConst_pos : 0 < aConst := by
  unfold aConst cB; positivity

lemma F1_bound (k : ℕ) (hk : 1 ≤ k) :
    4 * 3 ^ (k + 1) * (2 * (k : ℝ) + 2) ^ (k + 1)
      * (8 * (2 * (k : ℝ) + 2) * (4 * (k : ℝ) + 4) ^ 2) ^ (2 * k + 2) * 4 ^ (2 * k + 2)
    ≤ 4 * Real.exp cA * (k ! : ℝ) ^ 15 := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (3 : ℝ) ^ (k + 1) ≤ 9 ^ k := by
    have : (9 : ℝ) ^ k = 3 ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [this]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 * (k : ℝ) + 2) ^ (k + 1) ≤ 16 ^ k * (k : ℝ) ^ (2 * k) := by
    have : (16 : ℝ) ^ k * (k : ℝ) ^ (2 * k) = (4 * (k : ℝ)) ^ (2 * k) := by
      rw [mul_pow, pow_mul (4 : ℝ)]; norm_num
    rw [this]
    exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h3 : (8 * (2 * (k : ℝ) + 2) * (4 * (k : ℝ) + 4) ^ 2) ^ (2 * k + 2)
      ≤ (2048 ^ 4) ^ k * (k : ℝ) ^ (12 * k) := by
    have e : ((2048 : ℝ) ^ 4) ^ k * (k : ℝ) ^ (12 * k) = (2048 * (k : ℝ) ^ 3) ^ (4 * k) := by
      rw [mul_pow, ← pow_mul (2048 : ℝ), ← pow_mul (k : ℝ)]
      congr 2; omega
    rw [e]
    have hb : 8 * (2 * (k : ℝ) + 2) * (4 * (k : ℝ) + 4) ^ 2 ≤ 2048 * (k : ℝ) ^ 3 := by
      have : 8 * (2 * (k : ℝ) + 2) * (4 * (k : ℝ) + 4) ^ 2 ≤ 8 * (4 * k) * (8 * k) ^ 2 := by
        gcongr <;> linarith
      nlinarith
    have h1k : (1 : ℝ) ≤ 2048 * (k : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hkr
      linarith
    exact le_trans (pow_le_pow_left₀ (by positivity) hb _)
      (pow_le_pow_right₀ h1k (by omega))
  have h4 : (4 : ℝ) ^ (2 * k + 2) ≤ (4 ^ 4) ^ k := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h5 : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * (k ! : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    rw [div_le_iff₀ (by positivity)] at h
    rwa [← Real.exp_nat_mul, mul_one]
  have h6 : cA ^ k ≤ Real.exp cA * (k ! : ℝ) := by
    have hA : 0 ≤ cA := by unfold cA; have := c0_pos; positivity
    have h := Real.pow_div_factorial_le_exp cA hA k
    rwa [div_le_iff₀ (by positivity)] at h
  have h7 : (k : ℝ) ^ (2 * k) * (k : ℝ) ^ (12 * k) = ((k : ℝ) ^ k) ^ 14 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have h8 : ((k : ℝ) ^ k) ^ 14 ≤ (Real.exp 1 ^ 14) ^ k * (k ! : ℝ) ^ 14 := by
    refine le_trans (pow_le_pow_left₀ (by positivity) h5 14) (le_of_eq ?_)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 14]
  calc _ ≤ 4 * 9 ^ k * (16 ^ k * (k : ℝ) ^ (2 * k))
          * ((2048 ^ 4) ^ k * (k : ℝ) ^ (12 * k)) * (4 ^ 4) ^ k := by gcongr
    _ = 4 * c0 ^ k * ((k : ℝ) ^ (2 * k) * (k : ℝ) ^ (12 * k)) := by
        unfold c0; simp only [mul_pow]; ring
    _ ≤ 4 * c0 ^ k * ((Real.exp 1 ^ 14) ^ k * (k ! : ℝ) ^ 14) := by
        rw [h7]; have := c0_pos; gcongr
    _ = 4 * cA ^ k * (k ! : ℝ) ^ 14 := by unfold cA; rw [mul_pow]; ring
    _ ≤ 4 * (Real.exp cA * (k ! : ℝ)) * (k ! : ℝ) ^ 14 := by gcongr
    _ = _ := by ring

/-- The precision needed on the normalized moments is polynomial. -/
lemma inv_delta_bound (k : ℕ) (hk : 1 ≤ k) (C ε τ BD Bη S : ℝ) (hC : 1 ≤ C) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hτ : 0 < τ) (hBD : 1 ≤ BD) (hBη : 1 ≤ Bη)
    (hS1 : 1 ≤ S) (hSk : (k ! : ℝ) ≤ S) (hSD : BD ^ (4 * k + 4) ≤ S)
    (hSη : Bη ^ (4 * k + 4) ≤ S) (hSQ : (C / ε) ^ k ≤ S) (hSτ : τ⁻¹ ≤ S) :
    4 * (3 * C ^ 2) ^ (k + 1)
        * (4 * (2 * (k : ℝ) + 2) * (2 * ((4 * (k : ℝ) + 4) ^ 2 * (2 * (C * BD + Bη)))))
          ^ (2 * k + 2)
        * (C ^ 2 * (2 * (k : ℝ) + 2) / ε ^ 2) ^ (k + 1) * τ⁻¹
      ≤ cB * S ^ 43 := by
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  set N : ℝ := 8 * (2 * (k : ℝ) + 2) * (4 * (k : ℝ) + 4) ^ 2 with hN
  have hLam : 4 * (2 * (k : ℝ) + 2) * (2 * ((4 * (k : ℝ) + 4) ^ 2 * (2 * (C * BD + Bη))))
      = N * (2 * (C * BD + Bη)) := by rw [hN]; ring
  have hβ : 2 * (C * BD + Bη) ≤ 2 * C * (BD + Bη) := by
    have : Bη ≤ C * Bη := le_mul_of_one_le_left (by linarith) hC
    linarith
  have hsum : (BD + Bη) ^ (2 * k + 2) ≤ 2 ^ (2 * k + 2) * (2 * S) := by
    have h1 : (BD + Bη) ^ (2 * k + 2)
        ≤ 2 ^ (2 * k + 2 - 1) * (BD ^ (2 * k + 2) + Bη ^ (2 * k + 2)) :=
      add_pow_le (by linarith) (by linarith) _
    have h2 : BD ^ (2 * k + 2) ≤ S := le_trans (pow_le_pow_right₀ hBD (by omega)) hSD
    have h3 : Bη ^ (2 * k + 2) ≤ S := le_trans (pow_le_pow_right₀ hBη (by omega)) hSη
    exact le_trans h1 (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)
      (by positivity) (by positivity))
  have hLb : (N * (2 * (C * BD + Bη))) ^ (2 * k + 2)
      ≤ N ^ (2 * k + 2) * (4 ^ (2 * k + 2) * C ^ (2 * k + 2) * (2 * S)) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (pow_le_pow_left₀ (by positivity) hβ _) ?_
    rw [mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) (le_of_eq ?_)
    have : (4 : ℝ) ^ (2 * k + 2) = 2 ^ (2 * k + 2) * 2 ^ (2 * k + 2) := by
      rw [← mul_pow]; norm_num
    rw [this, mul_pow]; ring
  have hCε : (C ^ 2) ^ (k + 1) * C ^ (2 * k + 2) * (C ^ 2 / ε ^ 2) ^ (k + 1) ≤ S ^ 12 := by
    have h1 : (C ^ 2) ^ (k + 1) * C ^ (2 * k + 2) * (C ^ 2 / ε ^ 2) ^ (k + 1)
        = C ^ (4 * k + 4) * (C / ε) ^ (2 * k + 2) := by
      rw [← div_pow, ← pow_mul, ← pow_mul,
        show 2 * (k + 1) = 2 * k + 2 by omega, ← pow_add,
        show 2 * k + 2 + (2 * k + 2) = 4 * k + 4 by omega]
    have h2 : C ≤ C / ε := by
      rw [le_div_iff₀ hε]; exact mul_le_of_le_one_right hC0.le hε1
    have h3 : (1 : ℝ) ≤ C / ε := le_trans hC h2
    rw [h1]
    calc C ^ (4 * k + 4) * (C / ε) ^ (2 * k + 2)
        ≤ (C / ε) ^ (4 * k + 4) * (C / ε) ^ (2 * k + 2) := by gcongr
      _ = (C / ε) ^ (6 * k + 6) := by rw [← pow_add]; congr 1; omega
      _ ≤ (C / ε) ^ (k * 12) := pow_le_pow_right₀ h3 (by omega)
      _ = ((C / ε) ^ k) ^ 12 := pow_mul _ _ _
      _ ≤ S ^ 12 := pow_le_pow_left₀ (by positivity) hSQ _
  have hF1 := F1_bound k hk
  rw [← hN] at hF1
  have hF1' : 4 * 3 ^ (k + 1) * (2 * (k : ℝ) + 2) ^ (k + 1) * N ^ (2 * k + 2) * 4 ^ (2 * k + 2)
      ≤ 4 * Real.exp cA * S ^ 29 := by
    refine le_trans hF1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_trans (pow_le_pow_left₀ (by positivity) hSk 15) (pow_le_pow_right₀ hS1 (by omega))
  rw [hLam]
  have e : (C ^ 2 * (2 * (k : ℝ) + 2) / ε ^ 2) ^ (k + 1)
      = (2 * (k : ℝ) + 2) ^ (k + 1) * (C ^ 2 / ε ^ 2) ^ (k + 1) := by
    rw [← mul_pow]; congr 1; ring
  rw [e, mul_pow 3]
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  calc 4 * (3 ^ (k + 1) * (C ^ 2) ^ (k + 1)) * (N * (2 * (C * BD + Bη))) ^ (2 * k + 2)
          * ((2 * (k : ℝ) + 2) ^ (k + 1) * (C ^ 2 / ε ^ 2) ^ (k + 1)) * τ⁻¹
      ≤ 4 * (3 ^ (k + 1) * (C ^ 2) ^ (k + 1))
          * (N ^ (2 * k + 2) * (4 ^ (2 * k + 2) * C ^ (2 * k + 2) * (2 * S)))
          * ((2 * (k : ℝ) + 2) ^ (k + 1) * (C ^ 2 / ε ^ 2) ^ (k + 1)) * S := by
        gcongr
    _ = (4 * 3 ^ (k + 1) * (2 * (k : ℝ) + 2) ^ (k + 1) * N ^ (2 * k + 2) * 4 ^ (2 * k + 2))
          * ((C ^ 2) ^ (k + 1) * C ^ (2 * k + 2) * (C ^ 2 / ε ^ 2) ^ (k + 1)) * (2 * S * S) := by
        ring
    _ ≤ (4 * Real.exp cA * S ^ 29) * S ^ 12 * (2 * S * S) := by gcongr
    _ = cB * S ^ 43 := by unfold cB; ring

end MatrixSenseRank.Testing.Dev.Thm14
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Nat ENNReal

namespace MatrixSenseRank.Testing.Dev.Thm14

open MatrixSenseRank.Testing.Dev.Cum MatrixSenseRank.Testing.Dev.Bounds

local notation "κ" => cumulantPolynomial

/-! ### The theorem -/

lemma vec_sq {n : ℕ} (w : Fin n → ℝ) : vectorNorm w ^ 2 = ∑ i, w i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma sparse_le_one {n : ℕ} (k : ℕ) (w : Fin n → ℝ) (hw : 0 < vectorNorm w) :
    sparseDistance k w ≤ 1 := by
  refine csInf_le ⟨0, ?_⟩ ⟨0, ?_, ?_⟩
  · rintro d ⟨v, _, rfl⟩
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · simp [IsSparse]
  · rw [sub_zero, div_self hw.ne']

lemma tail_mass {n : ℕ} (k : ℕ) (w : Fin n → ℝ) (hw : 0 < vectorNorm w) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ε ≤ sparseDistance k w) (U : Finset (Fin n)) (hU : U.card ≤ k) :
    ε ^ 2 * vectorNorm w ^ 2 ≤ ∑ i ∈ Finset.univ \ U, w i ^ 2 := by
  classical
  set v : Fin n → ℝ := fun i => if i ∈ U then w i else 0 with hv
  have hsp : IsSparse k v := by
    refine le_trans (Finset.card_le_card fun i hi => ?_) hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv] at hi
    by_contra hc
    exact hi (if_neg hc)
  have h1 : ε ≤ vectorNorm (w - v) / vectorNorm w := by
    refine le_trans h (csInf_le ⟨0, ?_⟩ ⟨v, hsp, rfl⟩)
    rintro d ⟨v, _, rfl⟩
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 : vectorNorm (w - v) ^ 2 = ∑ i ∈ Finset.univ \ U, w i ^ 2 := by
    rw [vec_sq, Finset.sdiff_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, hv]
    split_ifs <;> simp
  rw [le_div_iff₀ hw] at h1
  rw [← h2, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hε hw.le) h1 2

lemma const_test {n : ℕ} (D η : Measure ℝ) [IsProbabilityMeasure D] [IsProbabilityMeasure η]
    (w : Fin n → ℝ) (b : Bool) :
    acceptance (detTest (T := 0) (fun _ => b) measurable_const) (labelLaw D η w)
      = if b then 1 else 0 := by
  rw [accept_det]
  cases b <;> simp

set_option maxHeartbeats 1000000 in
lemma main :
    ∃ a : ℝ, 0 < a ∧ ∃ d : ℕ, 1 ≤ d ∧
    ∀ (k : ℕ) (D η : Measure ℝ),
      IsProbabilityMeasure D → IsProbabilityMeasure η →
      FiniteMoments D (4 * k + 4) → FiniteMoments η (4 * k + 4) →
      rawMoment D 1 = 0 → rawMoment D 2 = 1 → 0 < cumulantFloor D k →
      ∀ (C ε : ℝ), 1 ≤ C → 0 < ε →
      ∃ (T : ℕ) (test : StatisticalTest ℝ T),
        T ≤ polynomialBound a d [(k.factorial : ℝ), rawMoment D (4 * k + 4),
          rawMoment η (4 * k + 4), (C / ε) ^ k, (cumulantFloor D k)⁻¹] ∧
        SparsityGuarantee test D η k ε C := by
  refine ⟨aConst, aConst_pos, 87, by norm_num, ?_⟩
  intro k D η _ _ hDf hηf hm1 hm2 hτ C ε hC hε
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  have hnorm : ∀ {n : ℕ} (w : Fin n → ℝ), 1 / C ≤ vectorNorm w → 0 < vectorNorm w :=
    fun w h => lt_of_lt_of_le (one_div_pos.mpr hC0) h
  by_cases hε1 : 1 < ε
  · refine ⟨0, detTest (fun _ => true) measurable_const, Nat.zero_le _, ?_⟩
    intro n w _ hw1 _
    rw [const_test]
    refine ⟨fun _ => by norm_num, fun h => absurd h (not_le.mpr ?_)⟩
    exact lt_of_le_of_lt (sparse_le_one k w (hnorm w hw1)) hε1
  rw [not_lt] at hε1
  by_cases hk0 : k = 0
  · refine ⟨0, detTest (fun _ => false) measurable_const, Nat.zero_le _, ?_⟩
    intro n w _ hw1 _
    rw [const_test]
    refine ⟨fun h => ?_, fun _ => by norm_num⟩
    exfalso
    have hw0 : ∀ i, w i = 0 := by
      intro i
      by_contra hi
      subst hk0
      have := Finset.card_eq_zero.mp (Nat.le_zero.mp h)
      have hm : i ∈ Finset.univ.filter (fun i => w i ≠ 0) := by simp [hi]
      rw [this] at hm
      exact absurd hm (Finset.notMem_empty _)
    have := hnorm w hw1
    simp [vectorNorm, hw0] at this
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨N, hNdef⟩ : ∃ x : ℕ, x = 4 * k + 4 := ⟨_, rfl⟩
  have hNeven : Even N := ⟨2 * k + 2, by omega⟩
  obtain ⟨τ, hτdef⟩ : ∃ x, x = cumulantFloor D k := ⟨_, rfl⟩
  obtain ⟨MD, hMD⟩ : ∃ x, x = rawMoment D N := ⟨_, rfl⟩
  obtain ⟨Mη, hMη⟩ : ∃ x, x = rawMoment η N := ⟨_, rfl⟩
  rw [← hNdef] at hDf hηf ⊢
  rw [← hτdef] at hτ ⊢
  rw [← hMD, ← hMη]
  have heven : ∀ (μ : Measure ℝ), 0 ≤ rawMoment μ N := by
    intro μ
    rw [rawMoment_eq]
    exact integral_nonneg fun x => hNeven.pow_nonneg x
  have hMD0 : 0 ≤ MD := by rw [hMD]; exact heven D
  have hMη0 : 0 ≤ Mη := by rw [hMη]; exact heven η
  have hQ0 : 0 ≤ (C / ε) ^ k := by positivity
  have hti : 0 ≤ τ⁻¹ := (inv_pos.mpr hτ).le
  have hK0 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  obtain ⟨S, hSdef⟩ : ∃ x : ℝ, x = 1 + [(k ! : ℝ), MD, Mη, (C / ε) ^ k, τ⁻¹].sum := ⟨_, rfl⟩
  have hSval : S = 1 + (k ! : ℝ) + MD + Mη + (C / ε) ^ k + τ⁻¹ := by
    rw [hSdef]; simp only [List.sum_cons, List.sum_nil]; ring
  have hS1 : 1 ≤ S := by rw [hSval]; linarith
  -- scales
  obtain ⟨BD, hBD⟩ : ∃ x : ℝ, x = (max 1 MD) ^ ((N : ℝ)⁻¹) := ⟨_, rfl⟩
  obtain ⟨Bη, hBη⟩ : ∃ x : ℝ, x = (max 1 Mη) ^ ((N : ℝ)⁻¹) := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by omega
  have hroot : ∀ M : ℝ, ((max 1 M) ^ ((N : ℝ)⁻¹)) ^ N = max 1 M := fun M =>
    Real.rpow_inv_natCast_pow (le_trans zero_le_one (le_max_left _ _)) hN0
  have hge1 : ∀ M : ℝ, 1 ≤ (max 1 M) ^ ((N : ℝ)⁻¹) := fun M =>
    Real.one_le_rpow (le_max_left _ _) (by positivity)
  have hBD1 : 1 ≤ BD := by rw [hBD]; exact hge1 _
  have hBη1 : 1 ≤ Bη := by rw [hBη]; exact hge1 _
  have hBDm : MD ≤ BD ^ N := by rw [hBD, hroot]; exact le_max_right _ _
  have hBηm : Mη ≤ Bη ^ N := by rw [hBη, hroot]; exact le_max_right _ _
  have hSD : BD ^ N ≤ S := by
    rw [hBD, hroot]; exact max_le hS1 (by rw [hSval]; linarith)
  have hSη : Bη ^ N ≤ S := by
    rw [hBη, hroot]; exact max_le hS1 (by rw [hSval]; linarith)
  obtain ⟨β, hβ⟩ : ∃ x : ℝ, x = 2 * (C * BD + Bη) := ⟨_, rfl⟩
  have hCBD : 1 ≤ C * BD := one_le_mul_of_one_le_of_one_le hC hBD1
  have hβ1 : 1 ≤ β := by rw [hβ]; linarith
  obtain ⟨R, hR⟩ : ∃ x : ℝ, x = (N : ℝ) ^ 2 * β := ⟨_, rfl⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hR1 : 1 ≤ R := by rw [hR]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hNr) hβ1
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  obtain ⟨L, hL⟩ : ∃ x : ℕ, x = 2 * k + 2 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ x : ℝ, x = (4 * (L : ℝ) * (2 * R)) ^ L := ⟨_, rfl⟩
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hΛbase : 1 ≤ 4 * (L : ℝ) * (2 * R) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact one_le_pow₀ hΛbase
  obtain ⟨θ, hθ⟩ : ∃ x : ℝ, x = (ε ^ 2 / (C ^ 2 * (2 * (k : ℝ) + 2))) ^ (k + 1) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    refine pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr ?_)
    have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    have h2 : 1 ≤ C ^ 2 * (2 * (k : ℝ) + 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (by linarith)
    linarith
  obtain ⟨W, hW⟩ : ∃ x : ℝ, x = 4 * (3 * C ^ 2) ^ (k + 1) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ (3 * C ^ 2) ^ (k + 1) := by
      refine one_le_pow₀ ?_
      have : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC
      linarith
    rw [hW]; linarith
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = θ * τ / (W * Λ) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  -- the cumulant floor is at most one
  have hfloor : ∀ j, 1 ≤ j → j ≤ k + 1 → τ ≤ |cumulant D (2 * j)| := by
    intro j hj hj'
    have := Finset.inf'_le (fun j : Fin (k + 1) => |cumulant D (2 * (j.val + 1))|)
      (Finset.mem_univ (⟨j - 1, by omega⟩ : Fin (k + 1)))
    simp only [show j - 1 + 1 = j by omega] at this
    rw [hτdef]; exact this
  have hk1 : cumulant D 1 = 0 := by
    unfold cumulant
    rw [cumulantPolynomial, Fin.sum_univ_zero, sub_zero]; exact hm1
  have hk2 : cumulant D 2 = 1 := by
    have h := recursion (rawMoment D) (rawMoment_zero D) 1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    unfold cumulant at hk1 ⊢
    simp only [zero_add, Nat.reduceAdd, Nat.sub_zero, Nat.sub_self, hk1, hm2, hm1,
      rawMoment_zero, mul_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul] at h
    exact h.symm
  have hτ1 : τ ≤ 1 := by
    have := hfloor 1 le_rfl (by omega)
    rw [mul_one, hk2, abs_one] at this
    exact this
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    calc θ * τ ≤ 1 * 1 := mul_le_mul hθ1 hτ1 hτ.le zero_le_one
      _ ≤ W * Λ := mul_le_mul hW1 hΛ1 zero_le_one (by positivity)
  -- sample size
  obtain ⟨T, hTdef⟩ : ∃ x : ℕ, x = polynomialBound aConst 87 [(k ! : ℝ), MD, Mη, (C / ε) ^ k, τ⁻¹] := ⟨_, rfl⟩
  have hTge : aConst * S ^ 87 ≤ (T : ℝ) := by
    rw [hTdef, hSdef]; exact Nat.le_ceil _
  have hTpos : (0 : ℝ) < T :=
    lt_of_lt_of_le (mul_pos aConst_pos (pow_pos (lt_of_lt_of_le one_pos hS1) _)) hTge
  have hTpos' : 0 < T := by exact_mod_cast hTpos
  have hsize : 20 * ((k : ℝ) + 1) / δ ^ 2 ≤ T := by
    have h1 : δ⁻¹ ≤ cB * S ^ 43 := by
      have e : δ⁻¹ = W * Λ * (C ^ 2 * (2 * (k : ℝ) + 2) / ε ^ 2) ^ (k + 1) * τ⁻¹ := by
        have et : (C ^ 2 * (2 * (k : ℝ) + 2) / ε ^ 2) ^ (k + 1) = θ⁻¹ := by
          rw [hθ, ← inv_pow, inv_div]
        rw [et, hδ, inv_div]
        field_simp
      have eΛ : Λ = (4 * (2 * (k : ℝ) + 2) * (2 * ((4 * (k : ℝ) + 4) ^ 2 * (2 * (C * BD + Bη)))))
          ^ (2 * k + 2) := by
        rw [hΛ, hR, hβ, hL, hNdef]; push_cast; ring
      rw [e, eΛ, hW]
      exact inv_delta_bound k hk C ε τ BD Bη S hC hε hε1 hτ hBD1 hBη1 hS1
        (by rw [hSval]; linarith) (hNdef ▸ hSD) (hNdef ▸ hSη) (by rw [hSval]; linarith) (by rw [hSval]; linarith)
    have h2 : 20 * ((k : ℝ) + 1) ≤ 40 * S := by
      have : (k : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.self_le_factorial k
      have : (k ! : ℝ) ≤ S := by rw [hSval]; linarith
      linarith
    have h3 : (δ⁻¹) ^ 2 ≤ (cB * S ^ 43) ^ 2 :=
      pow_le_pow_left₀ (inv_pos.mpr hδ0).le h1 2
    calc 20 * ((k : ℝ) + 1) / δ ^ 2 = 20 * ((k : ℝ) + 1) * (δ⁻¹) ^ 2 := by
          rw [inv_pow, div_eq_mul_inv]
      _ ≤ (40 * S) * (cB * S ^ 43) ^ 2 := mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
      _ = aConst * S ^ 87 := by unfold aConst; ring
      _ ≤ T := hTge
  -- the test
  obtain ⟨phat, hphat⟩ : ∃ x : (Fin T → ℝ) → ℕ → ℝ, x = fun s i =>
    (cumulantPolynomial (mhat s) (2 * i) - cumulant η (2 * i)) / cumulant D (2 * i) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ x : (Fin T → ℝ) → Bool, x = fun s => decide (|newt (phat s) (k + 1)| ≤ θ / 2) := ⟨_, rfl⟩
  have hgm : Measurable g := by
    have h1 : Measurable (fun s => newt (phat s) (k + 1)) := by
      refine meas_newt phat (fun i => ?_) (k + 1)
      rw [hphat]
      exact ((meas_cum (2 * i)).sub_const _).div_const _
    have h2 : MeasurableSet {s : Fin T → ℝ | |newt (phat s) (k + 1)| ≤ θ / 2} :=
      measurableSet_le h1.abs measurable_const
    refine measurable_to_countable' fun b => ?_
    cases b
    · have : g ⁻¹' {false} = {s | |newt (phat s) (k + 1)| ≤ θ / 2}ᶜ := by
        ext s; simp [hg]
      rw [this]; exact h2.compl
    · have : g ⁻¹' {true} = {s | |newt (phat s) (k + 1)| ≤ θ / 2} := by
        ext s; simp [hg]
      rw [this]; exact h2
  refine ⟨T, detTest g hgm, hTdef.le, ?_⟩
  intro n w hn hw1 hw2
  have hw0 := hnorm w hw1
  obtain ⟨μ, hμ⟩ : ∃ x, x = labelLaw D η w := ⟨_, rfl⟩
  have hlab := label D η N hDf hηf w
  rw [← hμ] at hlab
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  obtain ⟨z, hz⟩ : ∃ x : Fin n → ℝ, x = fun i => w i ^ 2 := ⟨_, rfl⟩
  have hz0 : ∀ i, 0 ≤ z i := fun i => by rw [hz]; exact sq_nonneg _
  have hzsum : ∑ i, z i = vectorNorm w ^ 2 := by rw [hz]; exact (vec_sq w).symm
  have hzC : ∑ i, z i ≤ C ^ 2 := by
    rw [hzsum]; exact pow_le_pow_left₀ hw0.le hw2 2
  -- cumulants and moments of the labels
  have hDk : ∀ j, 1 ≤ j → j ≤ N → |cumulant D j| ≤ ((j : ℝ) * (2 * BD)) ^ j := by
    intro j hj hjN
    refine cum_le (rawMoment D) N (2 * BD) (by linarith) (fun i hi hiN => ?_) j hj hjN
    exact lyap D N hNeven hDf BD (by linarith) (hMD ▸ hBDm) i hi hiN
  have hηk : ∀ j, 1 ≤ j → j ≤ N → |cumulant η j| ≤ ((j : ℝ) * (2 * Bη)) ^ j := by
    intro j hj hjN
    refine cum_le (rawMoment η) N (2 * Bη) (by linarith) (fun i hi hiN => ?_) j hj hjN
    exact lyap η N hNeven hηf Bη (by linarith) (hMη ▸ hBηm) i hi hiN
  have hyk : ∀ j, 1 ≤ j → j ≤ N → |cumulantPolynomial (rawMoment μ) j| ≤ ((j : ℝ) * β) ^ j := by
    intro j hj hjN
    have e := hlab.2 j hj hjN
    unfold cumulant at e
    rw [e]
    change |(∑ i, w i ^ j) * cumulant D j + cumulant η j| ≤ _
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    by_cases hj1 : j = 1
    · subst hj1
      rw [hk1, mul_zero, zero_add]
      refine le_trans (hηk 1 le_rfl hjN) ?_
      rw [pow_one, pow_one]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hβ]; linarith
    · have hj2 : 2 ≤ j := by omega
      have hsum : |∑ i, w i ^ j| ≤ C ^ j := by
        have h1 : |∑ i, w i ^ j| ≤ ∑ i, z i * C ^ (j - 2) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
          have hwi : |w i| ≤ C := by
            refine abs_le_of_sq_le_sq ?_ hC0.le
            have hzi : w i ^ 2 = z i := by rw [hz]
            rw [hzi]
            exact le_trans (Finset.single_le_sum (fun i _ => hz0 i) (Finset.mem_univ i)) hzC
          have e : |w i ^ j| = z i * |w i| ^ (j - 2) := by
            rw [abs_pow, hz]
            simp only
            rw [← sq_abs (w i), ← pow_add]
            congr 1; omega
          rw [e]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hwi _) (hz0 i)
        rw [← Finset.sum_mul] at h1
        refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hzC (by positivity))
          (le_of_eq ?_))
        rw [← pow_add]; congr 1; omega
      have h2 : |(∑ i, w i ^ j) * cumulant D j| ≤ ((j : ℝ) * (2 * (C * BD))) ^ j := by
        rw [abs_mul]
        refine le_trans (mul_le_mul hsum (hDk j hj hjN) (abs_nonneg _) (by positivity))
          (le_of_eq ?_)
        rw [← mul_pow]; congr 1; ring
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add h2 (hηk j hj hjN)) ?_)
      refine le_trans (pow_add_pow_le (by positivity) (by positivity) (by omega)) (le_of_eq ?_)
      rw [hβ]; congr 1; ring
  have hym : ∀ r, r ≤ N → |rawMoment μ r| ≤ R ^ r := by
    intro r hr
    have h1 := mom_le (rawMoment μ) (rawMoment_zero μ) N β (by linarith) hyk r hr
    refine le_trans h1 (pow_le_pow_left₀ (by positivity) ?_ r)
    rw [hR]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hr) 2
  -- concentration
  obtain ⟨P, hP⟩ : ∃ x, x = Measure.pi (fun _ : Fin T => μ) := ⟨_, rfl⟩
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  obtain ⟨bad, hbad⟩ : ∃ x : Set (Fin T → ℝ), x = ⋃ r ∈ Finset.Icc 1 L, {s | δ * R ^ r ≤ |mhat s r - rawMoment μ r|} := ⟨_, rfl⟩
  have hbadP : P.real bad ≤ 1 / 10 := by
    have h1 : P.real bad ≤ ∑ _r ∈ Finset.Icc 1 L, 1 / ((T : ℝ) * δ ^ 2) := by
      rw [hbad, hP]
      refine le_trans (measureReal_biUnion_finset_le _ _) (Finset.sum_le_sum fun r hr => ?_)
      rw [Finset.mem_Icc] at hr
      have h2r : 2 * r ≤ N := by omega
      refine le_trans (cheb μ T r hTpos' (hlab.1 _ h2r) (δ * R ^ r)
        (mul_pos hδ0 (pow_pos hR0 _))) ?_
      have h3 : rawMoment μ (2 * r) ≤ R ^ (2 * r) := le_trans (le_abs_self _) (hym _ h2r)
      refine le_trans (div_le_div_of_nonneg_right h3 (by positivity)) (le_of_eq ?_)
      have e : (δ * R ^ r) ^ 2 = δ ^ 2 * R ^ (2 * r) := by
        rw [mul_pow δ, ← pow_mul R, mul_comm r 2]
      have : R ^ (2 * r) ≠ 0 := (pow_pos hR0 _).ne'
      have : δ ≠ 0 := hδ0.ne'
      have : (T : ℝ) ≠ 0 := hTpos.ne'
      rw [e]
      field_simp
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    refine le_trans h1 ?_
    rw [div_le_iff₀ (pow_pos hδ0 2)] at hsize
    rw [mul_one_div, div_le_iff₀ (by positivity), hL]
    push_cast
    linarith
  -- accuracy off the bad set
  have hgood : ∀ s, s ∉ bad → |newt (phat s) (k + 1) - esym z (k + 1)| ≤ θ / 4 := by
    intro s hs
    have hmh : ∀ r, 1 ≤ r → r ≤ L → |mhat s r - rawMoment μ r| ≤ δ * R ^ r := by
      intro r hr hrL
      by_contra hc
      rw [hbad] at hs
      refine hs (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hr, hrL⟩) ?_)
      exact (not_le.mp hc).le
    have h2R : 0 < 2 * R := by linarith
    obtain ⟨a, ha⟩ : ∃ x : ℕ → ℝ, x = fun i => rawMoment μ i / (2 * R) ^ i := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ x : ℕ → ℝ, x = fun i => mhat s i / (2 * R) ^ i := ⟨_, rfl⟩
    have hhalf : ∀ r : ℕ, 1 ≤ r → R ^ r / (2 * R) ^ r ≤ 1 / 2 := by
      intro r hr
      have : R ^ r / (2 * R) ^ r = (1 / 2) ^ r := by
        rw [← div_pow]; congr 1; field_simp
      rw [this]
      exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have haa : ∀ i, 1 ≤ i → i ≤ L → |a i| ≤ 1 / 2 := by
      intro i hi hiL
      simp only [ha]
      rw [abs_div, abs_of_pos (pow_pos h2R i)]
      exact le_trans (div_le_div_of_nonneg_right (hym i (by omega)) (pow_pos h2R i).le)
        (hhalf i hi)
    have hab : ∀ i, 1 ≤ i → i ≤ L → |a i - b i| ≤ δ * (1 / 2) := by
      intro i hi hiL
      simp only [ha, hb]
      rw [← sub_div, abs_div, abs_of_pos (pow_pos h2R i), abs_sub_comm]
      refine le_trans (div_le_div_of_nonneg_right (hmh i hi hiL) (pow_pos h2R i).le) ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hhalf i hi) hδ0.le
    have haa1 : ∀ i, 1 ≤ i → i ≤ L → |a i| ≤ 1 := fun i hi hiL =>
      le_trans (haa i hi hiL) (by norm_num)
    have hbb : ∀ i, 1 ≤ i → i ≤ L → |b i| ≤ 1 := by
      intro i hi hiL
      have h1 := haa i hi hiL
      have h2 := hab i hi hiL
      have h3 := abs_sub_abs_le_abs_sub (b i) (a i)
      rw [abs_sub_comm (b i)] at h3
      linarith
    have hab' : ∀ i, 1 ≤ i → i ≤ L → |a i - b i| ≤ δ := fun i hi hiL =>
      le_trans (hab i hi hiL) (by linarith)
    have hcum : ∀ m, 1 ≤ m → m ≤ L →
        |cumulantPolynomial (mhat s) m - cumulantPolynomial (rawMoment μ) m| ≤ δ * Λ := by
      intro m hm hmL
      have h1 := cum_perturb a b L δ hδ0.le haa1 hbb hab' m hm hmL
      have ea : rawMoment μ = fun i => (2 * R) ^ i * a i := by
        funext i; simp only [ha]; field_simp
      have eb : mhat s = fun i => (2 * R) ^ i * b i := by
        funext i; simp only [hb]; field_simp
      rw [ea, eb, cum_scale _ _ _ hm, cum_scale _ _ _ hm, ← mul_sub, abs_mul,
        abs_of_pos (pow_pos h2R m), abs_sub_comm]
      refine le_trans (mul_le_mul_of_nonneg_left h1 (pow_pos h2R m).le) ?_
      have e : (2 * R) ^ m * (δ * (4 * (m : ℝ)) ^ m) = δ * (4 * (m : ℝ) * (2 * R)) ^ m := by
        rw [mul_pow (4 * (m : ℝ))]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hδ0.le
      have hmr : (m : ℝ) ≤ L := by exact_mod_cast hmL
      rw [hΛ]
      exact le_trans (pow_le_pow_left₀ (by positivity) (by gcongr) m)
        (pow_le_pow_right₀ hΛbase hmL)
    obtain ⟨δ1, hδ1def⟩ : ∃ x : ℝ, x = δ * Λ / τ := ⟨_, rfl⟩
    have hδ1val : δ1 = θ / W := by
      rw [hδ1def, hδ]
      have : W ≠ 0 := (lt_of_lt_of_le one_pos hW1).ne'
      have : Λ ≠ 0 := (lt_of_lt_of_le one_pos hΛ1).ne'
      field_simp
    have hδ10 : 0 ≤ δ1 := by rw [hδ1def]; positivity
    have hδ11 : δ1 ≤ 1 := by
      rw [hδ1val, div_le_one (lt_of_lt_of_le one_pos hW1)]; exact le_trans hθ1 hW1
    obtain ⟨p, hp⟩ : ∃ x : ℕ → ℝ, x = fun i => ∑ t, z t ^ i := ⟨_, rfl⟩
    have hpp : ∀ j, 1 ≤ j → j ≤ k + 1 → |phat s j - p j| ≤ δ1 := by
      intro j hj hj'
      have hfl := hfloor j hj hj'
      have hD0 : cumulant D (2 * j) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hfl; linarith
      have e := hlab.2 (2 * j) (by omega) (by omega)
      have ep : p j = ∑ t, w t ^ (2 * j) := by
        simp only [hp, hz, ← pow_mul]
      rw [← ep] at e
      have e2 : phat s j - p j
          = (cumulantPolynomial (mhat s) (2 * j) - cumulant μ (2 * j)) / cumulant D (2 * j) := by
        rw [e]; simp only [hphat]; field_simp; ring
      rw [e2, abs_div, hδ1def]
      unfold cumulant at hfl ⊢
      exact div_le_div₀ (by positivity) (hcum (2 * j) (by omega) (by omega)) hτ hfl
    have hC2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC
    have hC2pos : (0 : ℝ) < C ^ 2 := by positivity
    obtain ⟨P1, hP1⟩ : ∃ x : ℕ → ℝ, x = fun i => p i / (C ^ 2) ^ i := ⟨_, rfl⟩
    obtain ⟨P2, hP2⟩ : ∃ x : ℕ → ℝ, x = fun i => phat s i / (C ^ 2) ^ i := ⟨_, rfl⟩
    have hP1b : ∀ i, 1 ≤ i → i ≤ k + 1 → |P1 i| ≤ 1 := by
      intro i hi _
      simp only [hP1]
      have h0 : 0 ≤ p i := by rw [hp]; exact Finset.sum_nonneg fun t _ => pow_nonneg (hz0 t) _
      rw [abs_div, abs_of_pos (pow_pos hC2pos i), abs_of_nonneg h0, div_le_one (pow_pos hC2pos i)]
      rw [hp]
      exact le_trans (pow_sum_le z hz0 i hi)
        (pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => hz0 t) hzC i)
    have hP12 : ∀ i, 1 ≤ i → i ≤ k + 1 → |P1 i - P2 i| ≤ δ1 := by
      intro i hi hi'
      simp only [hP1, hP2]
      rw [← sub_div, abs_div, abs_of_pos (pow_pos hC2pos i), abs_sub_comm]
      exact le_trans (div_le_self (abs_nonneg _) (one_le_pow₀ hC2)) (hpp i hi hi')
    have hP2b : ∀ i, 1 ≤ i → i ≤ k + 1 → |P2 i| ≤ 2 := by
      intro i hi hi'
      have h1 := hP1b i hi hi'
      have h2 := hP12 i hi hi'
      have h3 := abs_sub_abs_le_abs_sub (P2 i) (P1 i)
      rw [abs_sub_comm (P2 i)] at h3
      linarith
    have hnp := newt_perturb P1 P2 (k + 1) δ1 hδ10 hP1b hP2b hP12 (k + 1) le_rfl
    have e1 : p = fun i => (C ^ 2) ^ i * P1 i := by
      funext i; simp only [hP1]; field_simp
    have e2 : phat s = fun i => (C ^ 2) ^ i * P2 i := by
      funext i; simp only [hP2]; field_simp
    have e3 : esym z (k + 1) = (C ^ 2) ^ (k + 1) * newt P1 (k + 1) := by
      rw [← newt_psum, ← hp, e1, newt_scale]
    have e4 : newt (phat s) (k + 1) = (C ^ 2) ^ (k + 1) * newt P2 (k + 1) := by
      rw [e2, newt_scale]
    rw [e3, e4, ← mul_sub, abs_mul, abs_of_pos (pow_pos hC2pos _), abs_sub_comm]
    refine le_trans (mul_le_mul_of_nonneg_left hnp (pow_pos hC2pos _).le) (le_of_eq ?_)
    rw [hδ1val, hW, mul_pow]
    have : (C ^ 2) ^ (k + 1) ≠ 0 := (pow_pos hC2pos _).ne'
    have : (3 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp
  rw [accept_det, ← hμ, ← hP]
  constructor
  · intro hsp
    have he0 : esym z (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have htc := (Finset.mem_powersetCard.mp ht).2
      have : ∃ i ∈ t, w i = 0 := by
        by_contra hc
        push Not at hc
        have : t ⊆ Finset.univ.filter (fun i => w i ≠ 0) := fun i hi => by
          simp [hc i hi]
        have := le_trans (Finset.card_le_card this) hsp
        omega
      obtain ⟨i, hi, hwi⟩ := this
      exact Finset.prod_eq_zero hi (by simp [hz, hwi])
    have hsub : badᶜ ⊆ {s | g s = true} := by
      intro s hs
      have h := hgood s hs
      rw [he0, sub_zero] at h
      simp only [hg, Set.mem_setOf_eq, decide_eq_true_eq]
      linarith
    have hbm : MeasurableSet bad := by
      rw [hbad]
      refine Finset.measurableSet_biUnion _ fun r _ => ?_
      have : Measurable (fun s : Fin T → ℝ => mhat s r) := by unfold mhat; fun_prop
      exact measurableSet_le measurable_const (this.sub_const _).abs
    have h1 := measureReal_mono (μ := P) hsub
    rw [probReal_compl_eq_one_sub hbm] at h1
    linarith
  · intro hfar
    have hlow : θ ≤ esym z (k + 1) := by
      obtain ⟨δ0, hδ0def⟩ : ∃ x : ℝ, x = ε ^ 2 / C ^ 2 := ⟨_, rfl⟩
      have hmass : ∀ U : Finset (Fin n), U.card ≤ k → δ0 ≤ ∑ i ∈ Finset.univ \ U, z i := by
        intro U hU
        rw [hz]
        refine le_trans ?_ (tail_mass k w hw0 ε hε.le hfar U hU)
        have h1 : (1 / C) ^ 2 ≤ vectorNorm w ^ 2 :=
          pow_le_pow_left₀ (one_div_pos.mpr hC0).le hw1 2
        have : δ0 = ε ^ 2 * (1 / C) ^ 2 := by rw [hδ0def]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have h := esym_lower z hz0 k δ0 (by rw [hδ0def]; positivity) hmass (k + 1) le_rfl
      have hfac : (((k + 1) ! : ℕ) : ℝ) ≤ (2 * (k : ℝ) + 2) ^ (k + 1) := by
        refine le_trans (b := ((k : ℝ) + 1) ^ (k + 1)) ?_
          (pow_le_pow_left₀ (by positivity) (by linarith) _)
        exact_mod_cast Nat.factorial_le_pow (k + 1)
      have he : 0 ≤ esym z (k + 1) :=
        Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun i _ => hz0 i
      have h2 := le_trans h (mul_le_mul_of_nonneg_right hfac he)
      have e : θ = δ0 ^ (k + 1) / (2 * (k : ℝ) + 2) ^ (k + 1) := by
        rw [hθ, ← div_pow, hδ0def]; congr 1; rw [div_div]
      rw [e, div_le_iff₀ (by positivity), mul_comm]
      exact h2
    have hsub : {s | g s = true} ⊆ bad := by
      intro s hs
      by_contra hc
      have h := hgood s hc
      simp only [hg, Set.mem_setOf_eq, decide_eq_true_eq] at hs
      have h1 := (abs_le.mp h).1
      have h2 := (abs_le.mp hs).2
      linarith
    exact le_trans (measureReal_mono hsub (measure_ne_top _ _)) hbadP

end MatrixSenseRank.Testing.Dev.Thm14

namespace MatrixSenseRank.Testing

theorem chk_theorem_14 :
    ∃ a : ℝ, 0 < a ∧ ∃ d : ℕ, 1 ≤ d ∧
    ∀ (k : ℕ) (D η : Measure ℝ),
      IsProbabilityMeasure D → IsProbabilityMeasure η →
      FiniteMoments D (4 * k + 4) → FiniteMoments η (4 * k + 4) →
      rawMoment D 1 = 0 → rawMoment D 2 = 1 → 0 < cumulantFloor D k →
      ∀ (C ε : ℝ), 1 ≤ C → 0 < ε →
      ∃ (T : ℕ) (test : StatisticalTest ℝ T),
        T ≤ polynomialBound a d [(k.factorial : ℝ), rawMoment D (4 * k + 4),
          rawMoment η (4 * k + 4), (C / ε) ^ k, (cumulantFloor D k)⁻¹] ∧
        SparsityGuarantee test D η k ε C :=
  Dev.Thm14.main

end MatrixSenseRank.Testing

end

theorem solution : type_of% @MatrixSenseRank.Testing.chk_theorem_14 := @MatrixSenseRank.Testing.chk_theorem_14

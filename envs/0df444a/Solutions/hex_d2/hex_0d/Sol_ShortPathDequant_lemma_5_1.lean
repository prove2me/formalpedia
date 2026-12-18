-- Prove2me | solution 1 for ShortPathDequant.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:46:22.052411+00:00
-- url     : https://prove2.me/submissions/64f15591-3e71-4951-8c0b-3a21f8eb276c

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog
import Theorems.hex_d2.hex_0e.Thm_ShortPathDequant_lemma_5_5

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
open Filter Topology

namespace L51

/-- The point mass of the product distribution is a product over the coordinates. -/
lemma flipWeight_eq_prod {n : ℕ} (q : ℝ) (t : Cube n) :
    flipWeight q t = ∏ i, (if t i = true then q else 1 - q) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  unfold flipWeight wt
  congr 2
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => t i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Sums of coordinatewise products over the cube factorise. -/
lemma sum_prod_eq {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ t : Cube n, ∏ i, g i (t i) = ∏ i, ∑ b : Bool, g i b :=
  (Fintype.prod_sum g).symm

lemma flipWeight_nonneg {n : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : Cube n) :
    0 ≤ flipWeight q t := by
  unfold flipWeight
  exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)

lemma flipWeight_sum {n : ℕ} (q : ℝ) : ∑ t : Cube n, flipWeight q t = 1 := by
  simp_rw [flipWeight_eq_prod]
  rw [sum_prod_eq (fun _ b => if b = true then q else 1 - q)]
  simp [Fintype.sum_bool]

/-- Hoeffding's lemma for a biased coin. -/
lemma bernoulli_hoeffding (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (l : ℝ) :
    q * Real.exp (l * (1 - q)) + (1 - q) * Real.exp (l * (-q)) ≤ Real.exp (l ^ 2 / 8) := by
  let μ : Measure Bool :=
    ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false
  have hq1' : 0 ≤ 1 - q := by linarith
  haveI : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hq0 hq1']
    simp
  have hint : ∀ g : Bool → ℝ, ∫ b, g b ∂μ = q * g true + (1 - q) * g false := by
    intro g
    have hi1 : Integrable g (Measure.dirac true) := Integrable.of_finite
    have hi2 : Integrable g (Measure.dirac false) := Integrable.of_finite
    rw [integral_add_measure (hi1.smul_measure ENNReal.ofReal_ne_top)
      (hi2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal hq1']
    simp [smul_eq_mul]
  let X : Bool → ℝ := fun b => (if b then 1 else 0) - q
  have hX0 : μ[X] = 0 := by
    rw [hint]
    simp only [X, if_true, Bool.false_eq_true, if_false]
    ring
  have hb : ∀ᵐ b ∂μ, X b ∈ Set.Icc (-q) (1 - q) :=
    ae_of_all _ fun b => by
      cases b <;> simp only [X, Set.mem_Icc, if_true, Bool.false_eq_true, if_false] <;>
        constructor <;> linarith
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_countable X).aemeasurable hb hX0).mgf_le l
  unfold mgf at h
  rw [hint] at h
  simp only [X, if_true, Bool.false_eq_true, if_false, zero_sub, sub_neg_eq_add,
    sub_add_cancel, nnnorm_one] at h
  convert h using 2
  push_cast
  ring

/-- The moment generating function of the weight. -/
lemma mgf_wt (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (l : ℝ) :
    ∑ t : Cube n, flipWeight q t * Real.exp (l * ((wt t : ℝ) - q * n))
      ≤ Real.exp (n * (l ^ 2 / 8)) := by
  classical
  have hwt : ∀ t : Cube n, (wt t : ℝ) = ∑ i, (if t i = true then (1 : ℝ) else 0) := by
    intro t
    unfold wt
    rw [Finset.card_filter]
    push_cast
    rfl
  have hprod : ∀ t : Cube n, flipWeight q t * Real.exp (l * ((wt t : ℝ) - q * n))
      = ∏ i, ((if t i = true then q else 1 - q) *
          Real.exp (l * ((if t i = true then (1 : ℝ) else 0) - q))) := by
    intro t
    rw [Finset.prod_mul_distrib, ← flipWeight_eq_prod, ← Real.exp_sum]
    congr 2
    rw [hwt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hprod]
  rw [sum_prod_eq (fun _ b => (if b = true then q else 1 - q) *
    Real.exp (l * ((if b = true then (1 : ℝ) else 0) - q)))]
  calc ∏ _i : Fin n, ∑ b : Bool, (if b = true then q else 1 - q) *
          Real.exp (l * ((if b = true then (1 : ℝ) else 0) - q))
      ≤ ∏ _i : Fin n, Real.exp (l ^ 2 / 8) := by
        apply Finset.prod_le_prod
        · intro i _
          rw [Fintype.sum_bool]
          simp only [if_true, Bool.false_eq_true, if_false]
          have := Real.exp_pos (l * (1 - q))
          have := Real.exp_pos (l * (0 - q))
          positivity
        · intro i _
          rw [Fintype.sum_bool]
          simp only [if_true, Bool.false_eq_true, if_false, zero_sub]
          exact bernoulli_hoeffding q hq0 hq1 l
    _ = Real.exp (n * (l ^ 2 / 8)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

/-- Hoeffding's inequality for the weight, upper tail. -/
lemma upper_tail (n : ℕ) (hn : 0 < n) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : ℝ)
    (hs : 0 ≤ s) :
    flipProb q (univ.filter fun t : Cube n => s ≤ (wt t : ℝ) - q * n)
      ≤ Real.exp (-(2 * s ^ 2 / n)) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set l := 4 * s / n with hl
  have hl0 : 0 ≤ l := by positivity
  have hm := mgf_wt n q hq0 hq1 l
  unfold flipProb
  calc ∑ t ∈ univ.filter (fun t : Cube n => s ≤ (wt t : ℝ) - q * n), flipWeight q t
      ≤ ∑ t ∈ univ.filter (fun t : Cube n => s ≤ (wt t : ℝ) - q * n),
          flipWeight q t * Real.exp (l * ((wt t : ℝ) - q * n) - l * s) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_filter] at ht
        have h1 : 1 ≤ Real.exp (l * ((wt t : ℝ) - q * n) - l * s) := by
          apply Real.one_le_exp
          nlinarith [ht.2]
        have := flipWeight_nonneg q hq0 hq1 t
        nlinarith
    _ ≤ ∑ t : Cube n, flipWeight q t * Real.exp (l * ((wt t : ℝ) - q * n) - l * s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun t _ _ => mul_nonneg (flipWeight_nonneg q hq0 hq1 t) (Real.exp_pos _).le
    _ = (∑ t : Cube n, flipWeight q t * Real.exp (l * ((wt t : ℝ) - q * n))) *
          Real.exp (-(l * s)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (n * (l ^ 2 / 8)) * Real.exp (-(l * s)) :=
        mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ = Real.exp (-(2 * s ^ 2 / n)) := by
        rw [← Real.exp_add]
        congr 1
        rw [hl]
        field_simp
        ring

/-- Hoeffding's inequality for the weight, lower tail. -/
lemma lower_tail (n : ℕ) (hn : 0 < n) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : ℝ)
    (hs : 0 ≤ s) :
    flipProb q (univ.filter fun t : Cube n => (wt t : ℝ) - q * n ≤ -s)
      ≤ Real.exp (-(2 * s ^ 2 / n)) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set l := 4 * s / n with hl
  have hl0 : 0 ≤ l := by positivity
  have hm := mgf_wt n q hq0 hq1 (-l)
  unfold flipProb
  calc ∑ t ∈ univ.filter (fun t : Cube n => (wt t : ℝ) - q * n ≤ -s), flipWeight q t
      ≤ ∑ t ∈ univ.filter (fun t : Cube n => (wt t : ℝ) - q * n ≤ -s),
          flipWeight q t * Real.exp (-l * ((wt t : ℝ) - q * n) - l * s) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_filter] at ht
        have h1 : 1 ≤ Real.exp (-l * ((wt t : ℝ) - q * n) - l * s) := by
          apply Real.one_le_exp
          nlinarith [ht.2]
        have := flipWeight_nonneg q hq0 hq1 t
        nlinarith
    _ ≤ ∑ t : Cube n, flipWeight q t * Real.exp (-l * ((wt t : ℝ) - q * n) - l * s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun t _ _ => mul_nonneg (flipWeight_nonneg q hq0 hq1 t) (Real.exp_pos _).le
    _ = (∑ t : Cube n, flipWeight q t * Real.exp (-l * ((wt t : ℝ) - q * n))) *
          Real.exp (-(l * s)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (n * ((-l) ^ 2 / 8)) * Real.exp (-(l * s)) :=
        mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ = Real.exp (-(2 * s ^ 2 / n)) := by
        rw [← Real.exp_add]
        congr 1
        rw [hl]
        field_simp
        ring

end L51

namespace L51

lemma qEtaN_le (k n : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hn : 1 ≤ n) :
    qEtaN k n η ≤ qEta k η := by
  unfold qEtaN qEta
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1 - η) ^ ((1 : ℝ) / k) ≤ (1 - η + η / n) ^ ((1 : ℝ) / k) :=
    Real.rpow_le_rpow (by linarith) (by have h0 : 0 ≤ η / n := (by positivity); linarith)
      (by positivity)
  linarith

lemma qEta_sub_qEtaN (k n : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hn : 1 ≤ n) :
    qEta k η - qEtaN k n η ≤ (η * (1 - η) ^ ((1 : ℝ) / k - 1) / (2 * k)) / n := by
  unfold qEtaN qEta
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set y := 1 - η with hy
  have hy0 : 0 < y := by rw [hy]; linarith
  set a : ℝ := (1 : ℝ) / k with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hk']; exact hk1
  set u := (η / n) / y with hu
  have hu0 : 0 ≤ u := by positivity
  have hb := rpow_one_add_le_one_add_mul_self (by linarith : (-1 : ℝ) ≤ u) ha0 ha1
  have hsplit : (y + η / n) ^ a = y ^ a * (1 + u) ^ a := by
    rw [← Real.mul_rpow hy0.le (by linarith)]
    congr 1
    rw [hu]
    field_simp
  have hya : 0 ≤ y ^ a := Real.rpow_nonneg hy0.le a
  have hmain : (y + η / n) ^ a - y ^ a ≤ a * y ^ (a - 1) * (η / n) := by
    rw [hsplit, Real.rpow_sub_one hy0.ne']
    have : y ^ a * (1 + u) ^ a ≤ y ^ a * (1 + a * u) := mul_le_mul_of_nonneg_left hb hya
    have e : y ^ a * (1 + a * u) - y ^ a = a * (y ^ a / y) * (η / n) := by
      rw [hu]
      field_simp
      ring
    linarith
  have e2 : a * y ^ (a - 1) * (η / n) = 2 * ((η * y ^ (a - 1) / (2 * k)) / n) := by
    rw [ha]
    field_simp
  have e3 : 1 - η + η / n = y + η / n := by rw [hy]
  rw [e3]
  linarith

lemma binEntropy_diff (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    0 ≤ Real.binEntropy b - Real.binEntropy a ∧
      Real.binEntropy b - Real.binEntropy a ≤ (-Real.log a) * (b - a) := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst heq
    simp
  obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Real.binEntropy
    (fun x => Real.log (1 - x) - Real.log x) hlt Real.binEntropy_continuous.continuousOn
    (fun x hx => Real.hasDerivAt_binEntropy (by linarith [hx.1]) (by linarith [hx.2]))
  have hba : 0 < b - a := by linarith
  have heq : Real.binEntropy b - Real.binEntropy a
      = (Real.log (1 - c) - Real.log c) * (b - a) := by
    rw [hderiv]
    field_simp
  rw [heq]
  constructor
  · apply mul_nonneg _ hba.le
    have : Real.log c ≤ Real.log (1 - c) :=
      Real.log_le_log (by linarith [hc.1]) (by linarith [hc.2])
    linarith
  · apply mul_le_mul_of_nonneg_right _ hba.le
    have h1 : Real.log (1 - c) ≤ 0 := Real.log_nonpos (by linarith [hc.2]) (by linarith [hc.1])
    have h2 : Real.log a ≤ Real.log c := Real.log_le_log ha hc.1.le
    linarith

lemma wt_le {n : ℕ} (t : Cube n) : wt t ≤ n := by
  unfold wt
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma log_flipWeight {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t : Cube n) :
    Real.log (flipWeight p t)
      = (wt t : ℝ) * Real.log p + ((n : ℝ) - wt t) * Real.log (1 - p) := by
  unfold flipWeight
  have h1p : 0 < 1 - p := by linarith
  rw [Real.log_mul (pow_ne_zero _ hp0.ne') (pow_ne_zero _ h1p.ne'), Real.log_pow, Real.log_pow,
    Nat.cast_sub (wt_le t)]

lemma flipWeight_pos {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t : Cube n) :
    0 < flipWeight p t := by
  unfold flipWeight
  have h1p : 0 < 1 - p := by linarith
  positivity

/-- The layer of weight `w` has `C(n, w)` points. -/
lemma choose_le_card_layer (n w : ℕ) :
    n.choose w ≤ (univ.filter fun t : Cube n => wt t = w).card := by
  classical
  have hc := Finset.card_powersetCard w (univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [← hc]
  let f : Finset (Fin n) → Cube n := fun A i => decide (i ∈ A)
  apply Finset.card_le_card_of_injOn f
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and]
    unfold wt
    rw [← hA.2]
    congr 1
    ext i
    simp [f]
  · intro A _ B _ hAB
    ext i
    have := congrFun hAB i
    simpa [f] using this

end L51

set_option maxHeartbeats 1000000 in
/-- **Lemma 5.1** (Typical-shell estimates), arXiv:2604.12131v1, pp. 23–24 (PDF 25–26).

Fix `k ≥ 1` and `η ∈ (0, 1)`. There are `C_{k,η} > 0` and `n₀` such that for all `n ≥ n₀`:
1. `2^{h(q_η)n − C n^{2/3}} ≤ |A_η| ≤ 2^{h(q_η)n + C n^{2/3}}`;
2. every `x ∈ A_η` has `2^{−h(q_η)n − C n^{2/3}} ≤ Pr[t = x] ≤ 2^{−h(q_η)n + C n^{2/3}}` under the
   product distribution with parameter `q_{η,n}`;
3. under the same distribution `Pr[t ∉ A_η] ≤ 2 e^{−2 n^{1/3}}`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((2 : ℝ) ^ (h (qEta k η) * n - Cc * (n : ℝ) ^ ((2 : ℝ) / 3))
          ≤ (typicalShell k n η).card ∧
        ((typicalShell k n η).card : ℝ)
          ≤ 2 ^ (h (qEta k η) * n + Cc * (n : ℝ) ^ ((2 : ℝ) / 3))) ∧
      (∀ x ∈ typicalShell k n η,
        (2 : ℝ) ^ (-(h (qEta k η) * n) - Cc * (n : ℝ) ^ ((2 : ℝ) / 3))
            ≤ flipWeight (qEtaN k n η) x ∧
          flipWeight (qEtaN k n η) x
            ≤ 2 ^ (-(h (qEta k η) * n) + Cc * (n : ℝ) ^ ((2 : ℝ) / 3))) ∧
      flipProb (qEtaN k n η) (univ.filter fun t => t ∉ typicalShell k n η)
        ≤ 2 * Real.exp (-2 * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  classical
  set q := qEta k η with hqdef
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ha0 : 0 < (1 - η) ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos (by linarith) _
  have ha1 : (1 - η) ^ ((1 : ℝ) / k) < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
  have hq0 : 0 < q := by rw [hqdef, qEta]; linarith
  have hq1 : q < 1 / 2 := by rw [hqdef, qEta]; linarith
  set C1 := η * (1 - η) ^ ((1 : ℝ) / k - 1) / (2 * k) with hC1
  have hC1nn : 0 ≤ C1 := by
    have : 0 ≤ (1 - η) ^ ((1 : ℝ) / k - 1) := Real.rpow_nonneg (by linarith) _
    positivity
  set L1 := Real.log (2 / q) with hL1
  set L2 := Real.log (4 / q) with hL2
  have hL1nn : 0 ≤ L1 := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith)
  have hL2nn : 0 ≤ L2 := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith)
  set K := L1 * (1 + C1) + L2 * (1 + C1) + 3 with hK
  have hKpos : 0 < K := by positivity
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K / Real.log 2, by positivity, ⌈2 * C1 / q⌉₊ + ⌈4 / q⌉₊ + 2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set qn := qEtaN k n η with hqndef
  have hqn_le : qn ≤ q := L51.qEtaN_le k n hk η hη0 hη1 hn1
  have hgap : q - qn ≤ C1 / n := L51.qEta_sub_qEtaN k n hk η hη0 hη1 hn1
  have hC1n : C1 / n ≤ q / 2 := by
    have h1 : 2 * C1 / q ≤ n := by
      have := Nat.le_ceil (2 * C1 / q)
      have h2 : (⌈2 * C1 / q⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈2 * C1 / q⌉₊ ≤ n by omega)
      linarith
    rw [div_le_iff₀ hnR]
    rw [div_le_iff₀ hq0] at h1
    nlinarith
  have h4n : 1 / (n : ℝ) ≤ q / 4 := by
    have h1 : 4 / q ≤ n := by
      have := Nat.le_ceil (4 / q)
      have h2 : (⌈4 / q⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈4 / q⌉₊ ≤ n by omega)
      linarith
    rw [div_le_iff₀ hnR]
    rw [div_le_iff₀ hq0] at h1
    nlinarith
  have hqn_ge : q / 2 ≤ qn := by linarith
  have hqn_pos : 0 < qn := by linarith
  have hqn_lt1 : qn < 1 := by linarith
  have hqn_half : qn ≤ 1 / 2 := by linarith
  set s := (n : ℝ) ^ ((2 : ℝ) / 3) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hn1R (by norm_num)
  have two_rpow : ∀ x : ℝ, (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := fun x => by
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
  have hhq : h q * Real.log 2 = Real.binEntropy q := by
    unfold h
    field_simp
  have hCc : K / Real.log 2 * Real.log 2 = K := by field_simp
  -- `-log qn ≤ L1`
  have hlogqn : -Real.log qn ≤ L1 := by
    rw [← Real.log_inv, hL1]
    apply Real.log_le_log (by positivity)
    rw [inv_le_comm₀ hqn_pos (by positivity), inv_div]
    linarith
  -- point masses on the shell (in nats)
  have hpm : ∀ t ∈ typicalShell k n η,
      |Real.log (flipWeight qn t) + n * Real.binEntropy q| ≤ L1 * (1 + C1) * s := by
    intro t ht
    have ht' : |(wt t : ℝ) - qn * n| ≤ s := (Finset.mem_filter.mp ht).2
    rw [L51.log_flipWeight qn hqn_pos hqn_lt1 t]
    have hHb : Real.binEntropy qn = -(qn * Real.log qn) - (1 - qn) * Real.log (1 - qn) := by
      rw [Real.binEntropy, Real.log_inv, Real.log_inv]
      ring
    have hdiff := L51.binEntropy_diff qn q hqn_pos hqn_le hq1.le
    have hratio : |Real.log qn - Real.log (1 - qn)| ≤ L1 := by
      have h1 : Real.log qn ≤ Real.log (1 - qn) := Real.log_le_log hqn_pos (by linarith)
      have h2 : Real.log (1 - qn) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      rw [abs_le]
      constructor <;> linarith
    have hid : (wt t : ℝ) * Real.log qn + ((n : ℝ) - wt t) * Real.log (1 - qn)
          + n * Real.binEntropy q
        = ((wt t : ℝ) - qn * n) * (Real.log qn - Real.log (1 - qn))
          + n * (Real.binEntropy q - Real.binEntropy qn) := by
      rw [hHb]
      ring
    rw [hid]
    have hA : |((wt t : ℝ) - qn * n) * (Real.log qn - Real.log (1 - qn))| ≤ s * L1 := by
      rw [abs_mul]
      exact mul_le_mul ht' hratio (abs_nonneg _) (by linarith)
    have hB : |(n : ℝ) * (Real.binEntropy q - Real.binEntropy qn)| ≤ L1 * C1 := by
      rw [abs_of_nonneg (mul_nonneg hnR.le hdiff.1)]
      calc (n : ℝ) * (Real.binEntropy q - Real.binEntropy qn)
          ≤ n * ((-Real.log qn) * (q - qn)) := mul_le_mul_of_nonneg_left hdiff.2 hnR.le
        _ ≤ n * (L1 * (C1 / n)) := by
            apply mul_le_mul_of_nonneg_left _ hnR.le
            apply mul_le_mul hlogqn hgap (by linarith) hL1nn
        _ = L1 * C1 := by field_simp
    calc |((wt t : ℝ) - qn * n) * (Real.log qn - Real.log (1 - qn))
          + n * (Real.binEntropy q - Real.binEntropy qn)|
        ≤ s * L1 + L1 * C1 := (abs_add_le _ _).trans (add_le_add hA hB)
      _ ≤ L1 * (1 + C1) * s := by
          nlinarith [mul_nonneg (mul_nonneg hL1nn hC1nn) (sub_nonneg.mpr hs1)]
  have hwlow : ∀ t ∈ typicalShell k n η,
      Real.exp (-(n * Real.binEntropy q) - K * s) ≤ flipWeight qn t := by
    intro t ht
    have h1 := (abs_le.mp (hpm t ht)).1
    rw [← Real.exp_log (L51.flipWeight_pos qn hqn_pos hqn_lt1 t)]
    apply Real.exp_le_exp.mpr
    have : L1 * (1 + C1) * s ≤ K * s := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith
    linarith
  have hwup : ∀ t ∈ typicalShell k n η,
      flipWeight qn t ≤ Real.exp (-(n * Real.binEntropy q) + K * s) := by
    intro t ht
    have h1 := (abs_le.mp (hpm t ht)).2
    rw [← Real.exp_log (L51.flipWeight_pos qn hqn_pos hqn_lt1 t)]
    apply Real.exp_le_exp.mpr
    have : L1 * (1 + C1) * s ≤ K * s := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith
    linarith
  -- part 1: the size of the shell
  have hcard_up : ((typicalShell k n η).card : ℝ) ≤ Real.exp (n * Real.binEntropy q + K * s) := by
    have h1 : ((typicalShell k n η).card : ℝ) * Real.exp (-(n * Real.binEntropy q) - K * s)
        ≤ 1 := by
      calc ((typicalShell k n η).card : ℝ) * Real.exp (-(n * Real.binEntropy q) - K * s)
          = ∑ _t ∈ typicalShell k n η, Real.exp (-(n * Real.binEntropy q) - K * s) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ typicalShell k n η, flipWeight qn t := Finset.sum_le_sum hwlow
        _ ≤ ∑ t : Cube n, flipWeight qn t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun t _ _ => L51.flipWeight_nonneg qn hqn_pos.le hqn_lt1.le t
        _ = 1 := L51.flipWeight_sum qn
    have e : Real.exp (n * Real.binEntropy q + K * s)
        = 1 / Real.exp (-(n * Real.binEntropy q) - K * s) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      ring
    rw [e, le_div_iff₀ (Real.exp_pos _)]
    exact h1
  have hcard_low : Real.exp (n * Real.binEntropy q - K * s) ≤ (typicalShell k n η).card := by
    set w0 := ⌊qn * n⌋₊ with hw0
    have hqnn : 0 ≤ qn * n := by positivity
    have hw0le : (w0 : ℝ) ≤ qn * n := Nat.floor_le hqnn
    have hw0gt : qn * n - 1 < w0 := by
      have := Nat.lt_floor_add_one (qn * n)
      linarith
    have hw0n : w0 ≤ n := by
      have : (w0 : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    -- the layer of weight `w0` lies in the shell
    have hlayer : (univ.filter fun t : Cube n => wt t = w0) ⊆ typicalShell k n η := by
      intro t ht
      rw [Finset.mem_filter] at ht
      simp only [typicalShell, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ht.2, abs_le]
      constructor <;> linarith
    have hchoose := L51.choose_le_card_layer n w0
    have h55 := lemma_5_5 n w0 hn1 hw0n
    -- entropy of the layer
    set p0 := (w0 : ℝ) / n with hp0
    have hp0_le : p0 ≤ qn := by rw [hp0, div_le_iff₀ hnR]; linarith
    have hp0_ge : q / 4 ≤ p0 := by
      rw [hp0, le_div_iff₀ hnR]
      have : qn * n - 1 ≥ (q / 2) * n - (q / 4) * n := by
        have h1 : (1 : ℝ) ≤ q / 4 * n := by
          rw [div_le_iff₀ hnR] at h4n
          linarith
        nlinarith
      nlinarith
    have hp0_pos : 0 < p0 := by linarith
    have hdiff := L51.binEntropy_diff p0 q hp0_pos (hp0_le.trans hqn_le) hq1.le
    have hlogp0 : -Real.log p0 ≤ L2 := by
      rw [← Real.log_inv, hL2]
      apply Real.log_le_log (by positivity)
      rw [inv_le_comm₀ hp0_pos (by positivity), inv_div]
      exact hp0_ge
    have hgap0 : q - p0 ≤ (C1 + 1) / n := by
      have h1 : qn - p0 ≤ 1 / n := by
        rw [hp0, sub_le_iff_le_add, ← add_div, le_div_iff₀ hnR]
        linarith
      rw [add_div]
      linarith
    have hent : n * Real.binEntropy q - L2 * (1 + C1) ≤ n * Real.binEntropy p0 := by
      have h1 : (n : ℝ) * (Real.binEntropy q - Real.binEntropy p0) ≤ L2 * (1 + C1) := by
        calc (n : ℝ) * (Real.binEntropy q - Real.binEntropy p0)
            ≤ n * ((-Real.log p0) * (q - p0)) := mul_le_mul_of_nonneg_left hdiff.2 hnR.le
          _ ≤ n * (L2 * ((C1 + 1) / n)) := by
              apply mul_le_mul_of_nonneg_left _ hnR.le
              apply mul_le_mul hlogp0 hgap0 (by linarith) hL2nn
          _ = L2 * (1 + C1) := by field_simp; ring
      nlinarith
    have hlogn : Real.log ((n : ℝ) + 1) ≤ 3 * s := by
      have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        (by norm_num : (0 : ℝ) < 2 / 3)
      have h2 : ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ (2 * n) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h3 : (2 * (n : ℝ)) ^ ((2 : ℝ) / 3) = 2 ^ ((2 : ℝ) / 3) * s := by
        rw [Real.mul_rpow (by norm_num) hnR.le]
      have h4 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
        calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h5 : 0 ≤ s := by linarith
      calc Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) / (2 / 3) := h1
        _ ≤ (2 ^ ((2 : ℝ) / 3) * s) / (2 / 3) := by rw [← h3]; gcongr
        _ ≤ (2 * s) / (2 / 3) := by gcongr
        _ = 3 * s := by ring
    have h55' : Real.exp (n * Real.binEntropy p0) / ((n : ℝ) + 1) ≤ n.choose w0 := by
      have e : (2 : ℝ) ^ ((n : ℝ) * h p0) = Real.exp (n * Real.binEntropy p0) := by
        rw [two_rpow]
        congr 1
        unfold h
        field_simp
      rw [← e]
      exact h55
    calc Real.exp (n * Real.binEntropy q - K * s)
        ≤ Real.exp (n * Real.binEntropy p0 - Real.log ((n : ℝ) + 1)) := by
          apply Real.exp_le_exp.mpr
          have : L2 * (1 + C1) + 3 * s ≤ K * s := by
            have h1 : L2 * (1 + C1) ≤ L2 * (1 + C1) * s := le_mul_of_one_le_right (by positivity) hs1
            have h2 : 0 ≤ L1 * (1 + C1) * s :=
              mul_nonneg (mul_nonneg hL1nn (by linarith)) (by linarith)
            rw [hK]
            nlinarith
          linarith
      _ = Real.exp (n * Real.binEntropy p0) / ((n : ℝ) + 1) := by
          rw [Real.exp_sub, Real.exp_log (by positivity)]
      _ ≤ n.choose w0 := h55'
      _ ≤ (univ.filter fun t : Cube n => wt t = w0).card := by exact_mod_cast hchoose
      _ ≤ (typicalShell k n η).card := by exact_mod_cast Finset.card_le_card hlayer
  -- part 3: the tail
  have htail : flipProb qn (univ.filter fun t => t ∉ typicalShell k n η)
      ≤ 2 * Real.exp (-2 * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
    have hsub : (univ.filter fun t => t ∉ typicalShell k n η)
        ⊆ (univ.filter fun t : Cube n => s ≤ (wt t : ℝ) - qn * n) ∪
          (univ.filter fun t : Cube n => (wt t : ℝ) - qn * n ≤ -s) := by
      intro t ht
      simp only [typicalShell, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases lt_abs.mp ht with h | h
      · left; exact ⟨Finset.mem_univ _, h.le⟩
      · right; exact ⟨Finset.mem_univ _, by linarith⟩
    have hu := L51.upper_tail n hnpos qn hqn_pos.le hqn_lt1.le s (by linarith)
    have hl := L51.lower_tail n hnpos qn hqn_pos.le hqn_lt1.le s (by linarith)
    have hexp : -(2 * s ^ 2 / n) = -2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have e1 : s ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
        norm_num
      have e2 : (n : ℝ) ^ ((4 : ℝ) / 3) / n = (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [show ((1 : ℝ) / 3) = (4 : ℝ) / 3 - 1 by norm_num, Real.rpow_sub_one hnR.ne']
      rw [e1, mul_div_assoc, e2]
      ring
    unfold flipProb at hu hl ⊢
    calc ∑ t ∈ univ.filter (fun t => t ∉ typicalShell k n η), flipWeight qn t
        ≤ ∑ t ∈ (univ.filter fun t : Cube n => s ≤ (wt t : ℝ) - qn * n) ∪
            (univ.filter fun t : Cube n => (wt t : ℝ) - qn * n ≤ -s), flipWeight qn t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun t _ _ => L51.flipWeight_nonneg qn hqn_pos.le hqn_lt1.le t
      _ ≤ ∑ t ∈ univ.filter (fun t : Cube n => s ≤ (wt t : ℝ) - qn * n), flipWeight qn t +
          ∑ t ∈ univ.filter (fun t : Cube n => (wt t : ℝ) - qn * n ≤ -s), flipWeight qn t :=
          by
            have hui := Finset.sum_union_inter
              (s₁ := univ.filter fun t : Cube n => s ≤ (wt t : ℝ) - qn * n)
              (s₂ := univ.filter fun t : Cube n => (wt t : ℝ) - qn * n ≤ -s)
              (f := flipWeight qn)
            have hnn : 0 ≤ ∑ t ∈ (univ.filter fun t : Cube n => s ≤ (wt t : ℝ) - qn * n) ∩
                (univ.filter fun t : Cube n => (wt t : ℝ) - qn * n ≤ -s), flipWeight qn t :=
              Finset.sum_nonneg fun t _ => L51.flipWeight_nonneg qn hqn_pos.le hqn_lt1.le t
            linarith
      _ ≤ Real.exp (-(2 * s ^ 2 / n)) + Real.exp (-(2 * s ^ 2 / n)) := add_le_add hu hl
      _ = 2 * Real.exp (-2 * (n : ℝ) ^ ((1 : ℝ) / 3)) := by rw [hexp]; ring
  -- assemble in base 2
  refine ⟨⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩, htail⟩
  · rw [two_rpow]
    convert hcard_low using 2
    rw [sub_mul, mul_right_comm, hhq, mul_right_comm, hCc]
    ring
  · rw [two_rpow]
    convert hcard_up using 2
    rw [add_mul, mul_right_comm, hhq, mul_right_comm, hCc]
    ring
  · rw [two_rpow]
    convert hwlow x hx using 2
    rw [sub_mul, neg_mul, mul_right_comm, hhq, mul_right_comm, hCc]
    ring
  · rw [two_rpow]
    convert hwup x hx using 2
    rw [add_mul, neg_mul, mul_right_comm, hhq, mul_right_comm, hCc]
    ring

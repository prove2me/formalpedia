-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.Supplement.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:13:40.209613+00:00
-- url     : https://prove2.me/submissions/be513298-27a9-4444-b8a7-6af2bb9754f6

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
import Theorems.hex_ec.hex_73.Thm_ConsumerMenuComplexity_Independent_lemma_3_1
open MeasureTheory Finset
open scoped NNReal ENNReal


namespace T41Core

lemma sum_odd (n : ℕ) : ∑ j ∈ range n, ((2:ℝ)*j+1) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_odd_mul (n : ℕ) : ∑ j ∈ range n, ((2:ℝ)*j+1)*(j+1) = (n:ℝ)*(n+1)*(4*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_odd_mul2 (n : ℕ) : ∑ j ∈ range n, ((2:ℝ)*j+1)*(j+1)^2 = (n:ℝ)*(n+1)*(3*n^2+n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

set_option maxHeartbeats 4000000 in
theorem core (S : ℕ) (hS : 2 ≤ S) (u Q1 Q2 P : ℕ → ℝ) (a b p : ℝ)
    (hu0 : u 0 = 0)
    (hu : ∀ j < S, u (j+1) = Q1 (j+1) * (((j:ℝ)+1)/S) + Q2 (j+1) * (((j:ℝ)+1)^2/(4*(S:ℝ)^2)) - P (j+1))
    (h1 : ∀ j < S, Q1 (j+1) * ((j:ℝ)/S) + Q2 (j+1) * ((j:ℝ)^2/(4*(S:ℝ)^2)) - P (j+1) ≤ u j)
    (h2 : ∀ j < S, a * (((j:ℝ)+1)/S) + b * (((j:ℝ)+1)^2/(4*(S:ℝ)^2)) - p ≤ u (j+1))
    (hq2 : ∀ j < S, 0 ≤ Q2 (j+1)) (ha : 0 ≤ a) (hb : b ≤ 1) (hp : 0 ≤ p) :
    3/4 * ((b - p) - a - b/2) + ∑ j ∈ range S, ((2*(S:ℝ)+1-2*((j:ℝ)+1))/(4*(S:ℝ)^2)) *
        (u (j+1) - Q1 (j+1) - Q2 (j+1)/2) ≤ (33*(S:ℝ)^3 + 2*S^2 + 1)/(96*S^3) ∧
    ((33*(S:ℝ)^3 + 2*S^2 + 1)/(96*S^3) ≤ 3/4 * ((b - p) - a - b/2) +
        ∑ j ∈ range S, ((2*(S:ℝ)+1-2*((j:ℝ)+1))/(4*(S:ℝ)^2)) * (u (j+1) - Q1 (j+1) - Q2 (j+1)/2) →
      a = 0 ∧ b = 1 ∧ p = 0 ∧ ∀ j < S, Q2 (j+1) = 0 ∧ Q1 (j+1) = (2*(j:ℝ)+1)/(4*S) ∧
        P (j+1) = ((j:ℝ)+1)*j/(4*(S:ℝ)^2)) := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  have hS' : 1 ≤ S' := by omega
  set s : ℝ := ((S'+1 : ℕ) : ℝ) with hs
  have hsS : s = (S':ℝ) + 1 := by simp [hs]
  have hS'1 : (1:ℝ) ≤ S' := by exact_mod_cast hS'
  have hs0 : 0 < s := by linarith
  set γ := (33*s^3 + 2*s^2 + 1)/(96*s^3) with hγ
  set sl1 : ℕ → ℝ := fun j => u j - (Q1 (j+1) * ((j:ℝ)/s) + Q2 (j+1) * ((j:ℝ)^2/(4*s^2)) - P (j+1))
    with hsl1
  set sl2 : ℕ → ℝ := fun j => u (j+1) - (a * (((j:ℝ)+1)/s) + b * (((j:ℝ)+1)^2/(4*s^2)) - p)
    with hsl2
  set fw : ℕ → ℝ := fun j => (2*s+1-2*((j:ℝ)+1))/(4*s^2) with hfw
  set cq : ℕ → ℝ := fun j => 1/2 - (2*(j:ℝ)+1)/(4*s) with hcq
  set A := ∑ j ∈ range (S'+1), fw j * (s * sl1 j + cq j * Q2 (j+1)) with hA
  set B := ∑ j ∈ range S', ((2*(j:ℝ)+1)/(4*s^2)) * sl2 j + (S':ℝ)/(4*s^2) * sl2 S' with hB
  set C := (22*s^2-3*s-1)/(24*s^2) * a + γ * (1 - b) + (2*s+1)/(4*s) * p with hC
  set L := 3/4 * ((b - p) - a - b/2) + ∑ j ∈ range (S'+1), fw j * (u (j+1) - Q1 (j+1) - Q2 (j+1)/2)
    with hL
  have hsl1n : ∀ j < S'+1, 0 ≤ sl1 j := fun j hj => by simp only [sl1]; linarith [h1 j hj]
  have hsl2n : ∀ j < S'+1, 0 ≤ sl2 j := fun j hj => by simp only [sl2]; linarith [h2 j hj]
  have hfwp : ∀ j < S'+1, 0 < fw j := by
    intro j hj
    have : (j:ℝ) + 1 ≤ S' + 1 := by exact_mod_cast hj
    simp only [fw]; apply div_pos _ (by positivity); linarith
  have hcqp : ∀ j < S'+1, 0 < cq j := by
    intro j hj
    have : (j:ℝ) + 1 ≤ S' + 1 := by exact_mod_cast hj
    simp only [cq]; rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have hAn : ∀ j ∈ range (S'+1), 0 ≤ fw j * (s * sl1 j + cq j * Q2 (j+1)) := by
    intro j hj; rw [mem_range] at hj
    exact mul_nonneg (hfwp j hj).le (add_nonneg (mul_nonneg hs0.le (hsl1n j hj))
      (mul_nonneg (hcqp j hj).le (hq2 j hj)))
  have hA0 : 0 ≤ A := sum_nonneg hAn
  have hBn : ∀ j ∈ range S', 0 ≤ ((2*(j:ℝ)+1)/(4*s^2)) * sl2 j := by
    intro j hj; rw [mem_range] at hj
    exact mul_nonneg (by positivity) (hsl2n j (by omega))
  have hB0 : 0 ≤ B := add_nonneg (sum_nonneg hBn)
    (mul_nonneg (by positivity) (hsl2n S' (by omega)))
  have hg1 : 0 < (22*s^2-3*s-1)/(24*s^2) := div_pos (by nlinarith) (by positivity)
  have hγp : 0 < γ := by positivity
  have hC0 : 0 ≤ C := by
    have : 0 ≤ 1 - b := by linarith
    positivity
  -- the identity
  have step1 : ∑ j ∈ range (S'+1), fw j * (u (j+1) - Q1 (j+1) - Q2 (j+1)/2) =
      ∑ j ∈ range (S'+1), fw j * ((1 - s) * u (j+1) + s * u j) - A := by
    rw [hA, ← sum_sub_distrib]
    apply sum_congr rfl; intro j hj; rw [mem_range] at hj
    have e := hu j hj
    simp only [sl1, fw, cq]
    rw [e]; field_simp; ring
  have step2 : ∑ j ∈ range (S'+1), fw j * ((1 - s) * u (j+1) + s * u j) =
      ∑ j ∈ range (S'+1), (-(2*(j:ℝ)+1)/(4*s^2)) * u (j+1) + u (S'+1) / (4*s) := by
    have hsplit : ∑ j ∈ range (S'+1), fw j * ((1 - s) * u (j+1) + s * u j) =
        ∑ j ∈ range (S'+1), fw j * (1 - s) * u (j+1) + ∑ j ∈ range (S'+1), fw j * s * u j := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
    have hshift : ∑ j ∈ range (S'+1), fw j * s * u j =
        ∑ j ∈ range (S'+1), fw (j+1) * s * u (j+1) - fw (S'+1) * s * u (S'+1) := by
      rw [sum_range_succ' (fun j => fw j * s * u j), sum_range_succ (fun j => fw (j+1) * s * u (j+1)),
        hu0]
      ring
    rw [hsplit, hshift, add_sub_assoc', ← sum_add_distrib]
    have hlast : - (fw (S'+1) * s * u (S'+1)) = u (S'+1) / (4*s) := by
      simp only [fw]; push_cast; rw [hsS]; field_simp; ring
    rw [sub_eq_add_neg, hlast]
    congr 1
    apply sum_congr rfl; intro j _
    simp only [fw]; push_cast; rw [hsS]; field_simp; ring
  have step3 : ∑ j ∈ range (S'+1), (-(2*(j:ℝ)+1)/(4*s^2)) * u (j+1) + u (S'+1) / (4*s) =
      ∑ j ∈ range (S'+1), (-(2*(j:ℝ)+1)/(4*s^2)) * (a * (((j:ℝ)+1)/s) + b * (((j:ℝ)+1)^2/(4*s^2)) - p)
        + (a * (((S':ℝ)+1)/s) + b * (((S':ℝ)+1)^2/(4*s^2)) - p) / (4*s) - B := by
    have hu' : ∀ j, u (j+1) = (a * (((j:ℝ)+1)/s) + b * (((j:ℝ)+1)^2/(4*s^2)) - p) + sl2 j := by
      intro j; simp only [sl2]; ring
    have e1 : ∑ j ∈ range (S'+1), (-(2*(j:ℝ)+1)/(4*s^2)) * u (j+1) =
        ∑ j ∈ range (S'+1), (-(2*(j:ℝ)+1)/(4*s^2)) * (a * (((j:ℝ)+1)/s) + b * (((j:ℝ)+1)^2/(4*s^2)) - p)
        + ∑ j ∈ range (S'+1), (-(2*(j:ℝ)+1)/(4*s^2)) * sl2 j := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; rw [hu' j]; ring
    rw [e1, hu' S', hB, sum_range_succ (fun j => (-(2*(j:ℝ)+1)/(4*s^2)) * sl2 j)]
    have e2 : ∑ j ∈ range S', (-(2*(j:ℝ)+1)/(4*s^2)) * sl2 j =
        - ∑ j ∈ range S', ((2*(j:ℝ)+1)/(4*s^2)) * sl2 j := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _; ring
    rw [e2]
    have hk : (-(2*(S':ℝ)+1)/(4*s^2)) * sl2 S' + sl2 S'/(4*s) = -((S':ℝ)/(4*s^2) * sl2 S') := by
      rw [hsS]; field_simp; ring
    have hk2 : (a * (((S':ℝ)+1)/s) + b * (((S':ℝ)+1)^2/(4*s^2)) - p + sl2 S') / (4*s) =
        (a * (((S':ℝ)+1)/s) + b * (((S':ℝ)+1)^2/(4*s^2)) - p) / (4*s) + sl2 S'/(4*s) := by ring
    rw [hk2]; linarith
  have step4 : ∑ j ∈ range (S'+1), (-(2*(j:ℝ)+1)/(4*s^2)) * (a * (((j:ℝ)+1)/s) + b * (((j:ℝ)+1)^2/(4*s^2)) - p)
        + (a * (((S':ℝ)+1)/s) + b * (((S':ℝ)+1)^2/(4*s^2)) - p) / (4*s)
        + 3/4 * ((b - p) - a - b/2) = γ - C := by
    have e : ∑ j ∈ range (S'+1), (-(2*(j:ℝ)+1)/(4*s^2)) * (a * (((j:ℝ)+1)/s) + b * (((j:ℝ)+1)^2/(4*s^2)) - p)
        = -(a/(4*s^3)) * ∑ j ∈ range (S'+1), ((2:ℝ)*j+1)*(j+1)
          - (b/(16*s^4)) * ∑ j ∈ range (S'+1), ((2:ℝ)*j+1)*(j+1)^2
          + (p/(4*s^2)) * ∑ j ∈ range (S'+1), ((2:ℝ)*j+1) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro j _; field_simp; ring
    rw [e, sum_odd_mul, sum_odd_mul2, sum_odd]
    simp only [C, γ]
    rw [hsS]; push_cast
    field_simp; ring
  have hid : L = γ - A - B - C := by
    rw [hL, step1, step2, step3]
    linear_combination step4
  refine ⟨?_, ?_⟩
  · linarith
  · intro hge
    clear_value L A B C sl1 sl2 fw cq γ
    have hA' : A = 0 := by linarith
    have hB' : B = 0 := by linarith
    have hC' : C = 0 := by linarith
    have ha0 : a = 0 := by
      have : 0 ≤ 1 - b := by linarith
      have h1' : 0 ≤ γ * (1-b) := by positivity
      have h2' : 0 ≤ (2*s+1)/(4*s) * p := by positivity
      have h3' : (22*s^2-3*s-1)/(24*s^2) * a = 0 := by
        rw [hC] at hC'; linarith [mul_nonneg hg1.le ha]
      rcases mul_eq_zero.1 h3' with h | h
      · linarith
      · exact h
    have hb1 : b = 1 := by
      have h2' : 0 ≤ (2*s+1)/(4*s) * p := by positivity
      have h1' : 0 ≤ γ * (1-b) := mul_nonneg hγp.le (by linarith)
      have : γ * (1 - b) = 0 := by rw [hC, ha0] at hC'; linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have hp0 : p = 0 := by
      have : (2*s+1)/(4*s) * p = 0 := by
        rw [hC, ha0, hb1] at hC'; linarith
      rcases mul_eq_zero.1 this with h | h
      · have : 0 < (2*s+1)/(4*s) := by positivity
        linarith
      · exact h
    -- B = 0 gives sl2 = 0
    have hsl2z : ∀ j < S'+1, sl2 j = 0 := by
      have hlast : 0 ≤ (S':ℝ)/(4*s^2) * sl2 S' := mul_nonneg (by positivity) (hsl2n S' (by omega))
      have hsum := sum_nonneg hBn
      rw [hB] at hB'
      have hs1 : ∑ j ∈ range S', ((2*(j:ℝ)+1)/(4*s^2)) * sl2 j = 0 := by linarith
      have hs2 : (S':ℝ)/(4*s^2) * sl2 S' = 0 := by linarith
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · have := (sum_eq_zero_iff_of_nonneg hBn).1 hs1 j (mem_range.2 hj)
        rcases mul_eq_zero.1 this with h | h
        · have : 0 < (2*(j:ℝ)+1)/(4*s^2) := by positivity
          linarith
        · exact h
      · rw [hj]
        rcases mul_eq_zero.1 hs2 with h | h
        · have : 0 < (S':ℝ)/(4*s^2) := div_pos (by linarith) (by positivity)
          linarith
        · exact h
    have huv : ∀ j < S'+1, u (j+1) = ((j:ℝ)+1)^2/(4*s^2) := by
      intro j hj
      have := hsl2z j hj
      rw [hsl2] at this; simp only at this; rw [ha0, hb1, hp0] at this; linarith
    rw [hA] at hA'
    have hAz := (sum_eq_zero_iff_of_nonneg hAn).1 hA'
    refine ⟨ha0, hb1, hp0, fun j hj => ?_⟩
    have hz := hAz j (mem_range.2 hj)
    rcases mul_eq_zero.1 hz with h | h
    · linarith [hfwp j hj]
    have hsl10 : sl1 j = 0 := by
      have := mul_nonneg hs0.le (hsl1n j hj)
      have := mul_nonneg (hcqp j hj).le (hq2 j hj)
      have h' : s * sl1 j = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · exact h''
    have hq20 : Q2 (j+1) = 0 := by
      have := mul_nonneg hs0.le (hsl1n j hj)
      have := mul_nonneg (hcqp j hj).le (hq2 j hj)
      have h' : cq j * Q2 (j+1) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · linarith [hcqp j hj]
      · exact h''
    have huj : u j = (j:ℝ)^2/(4*s^2) := by
      rcases j with _ | j
      · simp [hu0]
      · rw [huv j (by omega)]; push_cast; ring
    have e := hu j hj
    rw [hsl1] at hsl10; simp only at hsl10
    rw [huj, hq20] at hsl10
    rw [huv j hj, hq20] at e
    have hQ1' : Q1 (j+1) * s⁻¹ = (2*(j:ℝ)+1)/(4*s^2) := by
      linear_combination hsl10 - e
    have hQ1 : Q1 (j+1) = (2*(j:ℝ)+1)/(4*s) := by
      have : Q1 (j+1) = (Q1 (j+1) * s⁻¹) * s := by field_simp
      rw [this, hQ1']; field_simp
    refine ⟨hq20, hQ1, ?_⟩
    rw [hQ1] at e
    field_simp at e ⊢
    linarith

end T41Core


namespace ConsumerMenuComplexity.Independent
namespace T41Aux
open Basics

noncomputable def xs (S i : ℕ) : ℝ := (i:ℝ)/S
noncomputable def ys (S i : ℕ) : ℝ := (i:ℝ)^2/(4*(S:ℝ)^2)
noncomputable def fw (S i : ℕ) : ℝ := (2*(S:ℝ)+1-2*(i:ℝ))/(4*(S:ℝ)^2)
noncomputable def atom (S i : ℕ) : TypeSpace := typeAt (xs S i).toNNReal (ys S i).toNNReal
noncomputable def outside : TypeSpace := typeAt 0 1
noncomputable def prior (S : ℕ) : Measure TypeSpace :=
  ENNReal.ofReal (3/4) • Measure.dirac outside +
    ∑ j ∈ range S, ENNReal.ofReal (fw S (j+1)) • Measure.dirac (atom S (j+1))

lemma xs_nonneg (S i : ℕ) : 0 ≤ xs S i := by unfold xs; positivity
lemma ys_nonneg (S i : ℕ) : 0 ≤ ys S i := by unfold ys; positivity
@[simp] lemma atom0 (S i : ℕ) : ((atom S i 0 : ℝ≥0) : ℝ) = xs S i := by
  simp [atom, Real.coe_toNNReal _ (xs_nonneg S i)]
@[simp] lemma atom1 (S i : ℕ) : ((atom S i 1 : ℝ≥0) : ℝ) = ys S i := by
  simp [atom, Real.coe_toNNReal _ (ys_nonneg S i)]
@[simp] lemma outside0 : ((outside 0 : ℝ≥0) : ℝ) = 0 := by simp [outside]
@[simp] lemma outside1 : ((outside 1 : ℝ≥0) : ℝ) = 1 := by simp [outside]

lemma fw_pos {S j : ℕ} (hj : j < S) : 0 < fw S (j+1) := by
  have : (j:ℝ) + 1 ≤ S := by exact_mod_cast hj
  have hS : (0:ℝ) < S := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  unfold fw; push_cast; apply div_pos _ (by positivity); linarith

lemma integral_prior (S : ℕ) (g : TypeSpace → ℝ) :
    ∫ v, g v ∂prior S = 3/4 * g outside + ∑ j ∈ range S, fw S (j+1) * g (atom S (j+1)) := by
  have hi : ∀ (c : ℝ) (a : TypeSpace), Integrable g (ENNReal.ofReal c • Measure.dirac a) :=
    fun c a => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [prior, integral_add_measure (hi _ _) ((integrable_finsetSum_measure).2 (fun j _ => hi _ _)),
    integral_finsetSum_measure (fun j _ => hi _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  congr 1
  · rw [ENNReal.toReal_ofReal (by norm_num)]
  · apply sum_congr rfl; intro j hj
    rw [ENNReal.toReal_ofReal (fw_pos (mem_range.1 hj)).le]

lemma lintegral_prior (S : ℕ) (g : TypeSpace → ℝ≥0∞) :
    ∫⁻ v, g v ∂prior S = ENNReal.ofReal (3/4) * g outside +
      ∑ j ∈ range S, ENNReal.ofReal (fw S (j+1)) * g (atom S (j+1)) := by
  rw [prior, lintegral_add_measure, lintegral_finsetSum_measure]
  simp [lintegral_smul_measure, lintegral_dirac]

lemma sum_fw (S : ℕ) (n : ℕ) : ∑ j ∈ range n, (2*(S:ℝ)+1-2*((j:ℝ)+1)) = n * (2*S - n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma prior_prob {S : ℕ} (hS : 1 ≤ S) : IsProbabilityMeasure (prior S) := by
  constructor
  have h := lintegral_prior S (fun _ => 1)
  rw [lintegral_one] at h
  rw [h]
  simp only [mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => (fw_pos (mem_range.1 hj)).le),
    ← ENNReal.ofReal_add (by norm_num) (sum_nonneg (fun j hj => (fw_pos (mem_range.1 hj)).le))]
  have : ∑ j ∈ range S, fw S (j+1) = 1/4 := by
    unfold fw
    rw [← sum_div]; push_cast; rw [sum_fw]
    have : (S:ℝ) ≠ 0 := by have : (1:ℝ) ≤ S := by exact_mod_cast hS
                           linarith
    field_simp; ring
  rw [this]; norm_num

noncomputable def Lreal (S : ℕ) (N : Mechanism) : ℝ :=
  3/4 * ((N.q outside 1 - N.s outside) - N.q outside 0 - N.q outside 1 / 2) +
    ∑ j ∈ range S, fw S (j+1) *
      (utility N (atom S (j+1)) - N.q (atom S (j+1)) 0 - N.q (atom S (j+1)) 1 / 2)

lemma lagrangian_prior {S : ℕ} {N : Mechanism} (hN : Admissible N) :
    lagrangian (prior S) ![1, 1/2] N = ((Lreal S N : ℝ) : EReal) := by
  have hEU : expectedUtility (prior S) N =
      ((3/4 * utility N outside + ∑ j ∈ range S, fw S (j+1) * utility N (atom S (j+1)) : ℝ) : EReal) := by
    unfold expectedUtility
    rw [lintegral_prior]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    rw [sum_congr rfl (fun j hj => (ENNReal.ofReal_mul (fw_pos (mem_range.1 hj)).le).symm)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj =>
      mul_nonneg (fw_pos (mem_range.1 hj)).le (utility_nonneg hN _))]
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) (utility_nonneg hN _))
      (sum_nonneg (fun j hj => mul_nonneg (fw_pos (mem_range.1 hj)).le (utility_nonneg hN _)))]
    rw [EReal.coe_ennreal_ofReal, max_eq_left]
    exact add_nonneg (mul_nonneg (by norm_num) (utility_nonneg hN _))
      (sum_nonneg (fun j hj => mul_nonneg (fw_pos (mem_range.1 hj)).le (utility_nonneg hN _)))
  unfold lagrangian
  rw [hEU, ← EReal.coe_sub]
  congr 1
  unfold supply Lreal
  rw [integral_prior, integral_prior]
  have huo : utility N outside = N.q outside 1 - N.s outside := by
    rw [utility_eq]; simp
  rw [huo]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  have hs : ∑ j ∈ range S, fw S (j+1) *
      (utility N (atom S (j+1)) - N.q (atom S (j+1)) 0 - N.q (atom S (j+1)) 1 / 2) =
      ∑ j ∈ range S, fw S (j+1) * utility N (atom S (j+1)) -
      ∑ j ∈ range S, fw S (j+1) * N.q (atom S (j+1)) 0 -
      (1/2) * ∑ j ∈ range S, fw S (j+1) * N.q (atom S (j+1)) 1 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]; apply sum_congr rfl; intros; ring
  rw [hs]; ring


/-! ### The menu (3) and its selection mechanism -/

noncomputable def kidx (S : ℕ) (x : ℝ) : ℕ := (fun c : ℤ => max 1 (min S c.toNat)) (⌈(S:ℝ) * x⌉)
noncomputable def optI (S k : ℕ) : Option := option ((2*(k:ℝ)-1)/(4*S)) 0 ((k:ℝ)*(k-1)/(4*(S:ℝ)^2))
noncomputable def gval (S k : ℕ) (x : ℝ) : ℝ := (2*(k:ℝ)-1)/(4*S) * x - (k:ℝ)*(k-1)/(4*(S:ℝ)^2)

lemma optI_util (S k : ℕ) (v : TypeSpace) : optionUtility (optI S k) v = gval S k (v 0) := by
  simp [optionUtility_eq, optI, option, gval]

noncomputable def starChoice (S : ℕ) (v : TypeSpace) : Option :=
  if ((v 1 : ℝ≥0) : ℝ) ≤ gval S (kidx S (v 0)) (v 0) then optI S (kidx S (v 0)) else option 0 1 0

noncomputable def mstar (S : ℕ) : Mechanism where
  q v := (starChoice S v).1
  s v := (starChoice S v).2

def menuS (S : ℕ) : Set Option :=
  {o | o = nullOption ∨ o = option 0 1 0 ∨ ∃ k, 1 ≤ k ∧ k ≤ S ∧ o = optI S k}

lemma kidx_bounds {S : ℕ} (hS : 1 ≤ S) (x : ℝ) : 1 ≤ kidx S x ∧ kidx S x ≤ S := by
  unfold kidx; simp only
  exact ⟨le_max_left _ _, max_le hS (min_le_left _ _)⟩

lemma kidx_spec {S : ℕ} (hS : 1 ≤ S) {x : ℝ} (hx : 0 ≤ x) :
    (kidx S x = 1 ∨ (kidx S x : ℝ) - 1 < S * x) ∧ ((S:ℝ) * x ≤ kidx S x ∨ kidx S x = S) := by
  have h1 := Int.le_ceil ((S:ℝ) * x)
  have h2 := Int.ceil_lt_add_one ((S:ℝ) * x)
  unfold kidx; simp only
  set c := ⌈(S:ℝ) * x⌉
  rcases le_or_gt c 0 with hc | hc
  · have : c.toNat = 0 := Int.toNat_eq_zero.2 hc
    rw [this, _root_.min_zero, max_eq_left (zero_le_one)]
    refine ⟨Or.inl rfl, Or.inl ?_⟩
    have : (c:ℝ) ≤ 0 := by exact_mod_cast hc
    push_cast; linarith
  · have hm : ((c.toNat : ℕ) : ℝ) = c := by
      have : ((c.toNat : ℤ)) = c := Int.toNat_of_nonneg hc.le
      exact_mod_cast this
    have hm1 : 1 ≤ c.toNat := by omega
    rcases le_or_gt c.toNat S with hcs | hcs
    · rw [min_eq_right hcs, max_eq_right hm1]
      refine ⟨Or.inr ?_, Or.inl ?_⟩ <;> rw [hm] <;> linarith
    · rw [min_eq_left hcs.le, max_eq_right hS]
      refine ⟨Or.inr ?_, Or.inr rfl⟩
      have : (S:ℝ) + 1 ≤ c.toNat := by exact_mod_cast hcs
      rw [hm] at this; linarith

lemma gval_le {S : ℕ} (hS : 1 ≤ S) {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj1 : 1 ≤ j) (hjS : j ≤ S) :
    gval S j x ≤ gval S (kidx S x) x := by
  obtain ⟨hk1, hkS⟩ := kidx_bounds hS x
  obtain ⟨hA, hB⟩ := kidx_spec hS hx
  set k := kidx S x
  have hSpos : (0:ℝ) < S := by exact_mod_cast hS
  have key : gval S k x - gval S j x = ((k:ℝ) - j) * (2 * (S * x) - ((k:ℝ) + j - 1)) / (4 * (S:ℝ)^2) := by
    unfold gval; field_simp; ring
  have : 0 ≤ ((k:ℝ) - j) * (2 * (S * x) - ((k:ℝ) + j - 1)) := by
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · have hk2 : k ≠ 1 := by omega
      have hA' : (k:ℝ) - 1 < S * x := hA.resolve_left hk2
      have : (j:ℝ) + 1 ≤ k := by exact_mod_cast hjk
      apply mul_nonneg <;> linarith
    · subst hjk; simp
    · have hkS' : k ≠ S := by omega
      have hB' : (S:ℝ) * x ≤ k := hB.resolve_right hkS'
      have : (k:ℝ) + 1 ≤ j := by exact_mod_cast hjk
      apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
  have : 0 ≤ gval S k x - gval S j x := by rw [key]; positivity
  linarith

lemma selected_mstar (S : ℕ) (v : TypeSpace) : selected (mstar S) v = starChoice S v := rfl

lemma optI_valid {S k : ℕ} (hk1 : 1 ≤ k) (hkS : k ≤ S) : ValidOption (optI S k) := by
  have hS : (1:ℝ) ≤ S := by exact_mod_cast hk1.trans hkS
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hk' : (k:ℝ) ≤ S := by exact_mod_cast hkS
  have hq0 : 0 ≤ (2*(k:ℝ)-1)/(4*S) := div_nonneg (by linarith) (by positivity)
  have hq1 : (2*(k:ℝ)-1)/(4*S) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp [optI, option, hq0, hq1]
  · simp [optI, option, hq1]
  · simp only [optI, option]; apply div_nonneg _ (by positivity); nlinarith

lemma menuS_valid {S : ℕ} : ValidMenu (menuS S) := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro o (rfl | rfl | ⟨k, hk1, hkS, rfl⟩)
  · refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp [nullOption, option]
    · simp [nullOption, option]
    · simp [nullOption, option]
  · refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp [option]
    · simp [option]
    · simp [option]
  · exact optI_valid hk1 hkS

lemma mstar_utility {S : ℕ} (v : TypeSpace) :
    utility (mstar S) v = max (gval S (kidx S (v 0)) (v 0)) (v 1 : ℝ) := by
  rw [utility_eq_optionUtility, selected_mstar, starChoice]
  split_ifs with h
  · rw [optI_util, max_eq_left h]
  · push Not at h
    rw [max_eq_right h.le]; simp [optionUtility_eq, option]

lemma mstar_selects {S : ℕ} (hS : 1 ≤ S) : Selects (menuS S) (mstar S) := by
  intro v
  refine ⟨?_, ?_⟩
  · rw [selected_mstar, starChoice]
    split_ifs
    · obtain ⟨h1, h2⟩ := kidx_bounds hS (v 0)
      exact Or.inr (Or.inr ⟨_, h1, h2, rfl⟩)
    · exact Or.inr (Or.inl rfl)
  · rw [mstar_utility]
    rintro o (rfl | rfl | ⟨k, hk1, hkS, rfl⟩)
    · simp only [optionUtility_eq, nullOption, option]; simp
    · simp only [optionUtility_eq, option]; simp
    · rw [optI_util]; exact le_max_of_le_left (gval_le hS (v 0).2 hk1 hkS)

lemma mstar_measurable_k (S : ℕ) : Measurable (fun v : TypeSpace => kidx S (v 0)) := by
  have hx : Measurable (fun v : TypeSpace => ((v 0 : ℝ≥0) : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply 0)
  have e : (fun v : TypeSpace => kidx S (v 0)) = (fun c : ℤ => max 1 (min S c.toNat)) ∘
      (fun v : TypeSpace => ⌈(S:ℝ) * ((v 0 : ℝ≥0) : ℝ)⌉) := by funext v; rfl
  rw [e]
  exact Measurable.comp (g := fun c : ℤ => max 1 (min S c.toNat)) Measurable.of_discrete
    (measurable_const.mul hx).ceil

lemma mstar_admissible {S : ℕ} (hS : 1 ≤ S) : Admissible (mstar S) := by
  have hk := mstar_measurable_k S
  have hx : Measurable (fun v : TypeSpace => ((v 0 : ℝ≥0) : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply 0)
  have hy : Measurable (fun v : TypeSpace => ((v 1 : ℝ≥0) : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply 1)
  have hG : Measurable (fun v : TypeSpace => gval S (kidx S (v 0)) (v 0)) := by
    have e : (fun v : TypeSpace => gval S (kidx S (v 0)) (v 0)) = fun v =>
        ((fun k : ℕ => (2*(k:ℝ)-1)/(4*S)) (kidx S (v 0))) * ((v 0 : ℝ≥0) : ℝ) -
        (fun k : ℕ => (k:ℝ)*(k-1)/(4*(S:ℝ)^2)) (kidx S (v 0)) := by
      funext v; rfl
    rw [e]
    exact ((Measurable.comp (g := fun k : ℕ => (2*(k:ℝ)-1)/(4*S)) measurable_from_nat hk).mul hx).sub
      (Measurable.comp (g := fun k : ℕ => (k:ℝ)*(k-1)/(4*(S:ℝ)^2)) measurable_from_nat hk)
  have hset : MeasurableSet {v : TypeSpace | ((v 1 : ℝ≥0) : ℝ) ≤ gval S (kidx S (v 0)) (v 0)} :=
    measurableSet_le hy hG
  have hq : Measurable (mstar S).q := by
    have e : (mstar S).q = fun v => if v ∈ {v : TypeSpace | ((v 1 : ℝ≥0) : ℝ) ≤
        gval S (kidx S (v 0)) (v 0)} then (fun k : ℕ => (optI S k).1) (kidx S (v 0))
        else (option 0 1 0).1 := by
      funext v; simp only [mstar, starChoice, Set.mem_ofPred_eq]; split_ifs <;> rfl
    rw [e]; exact Measurable.ite hset
      (Measurable.comp (g := fun k : ℕ => (optI S k).1) measurable_from_nat hk) measurable_const
  have hs : Measurable (mstar S).s := by
    have e : (mstar S).s = fun v => if v ∈ {v : TypeSpace | ((v 1 : ℝ≥0) : ℝ) ≤
        gval S (kidx S (v 0)) (v 0)} then (fun k : ℕ => (optI S k).2) (kidx S (v 0))
        else (option 0 1 0).2 := by
      funext v; simp only [mstar, starChoice, Set.mem_ofPred_eq]; split_ifs <;> rfl
    rw [e]; exact Measurable.ite hset
      (Measurable.comp (g := fun k : ℕ => (optI S k).2) measurable_from_nat hk) measurable_const
  exact admissible_of_selects menuS_valid (mstar_selects hS) hq hs

lemma kidx_atom {S i : ℕ} (hi1 : 1 ≤ i) (hiS : i ≤ S) : kidx S (xs S i) = i := by
  have hS : (0:ℝ) < S := by exact_mod_cast (lt_of_lt_of_le hi1 hiS)
  unfold kidx xs; simp only
  rw [show (S:ℝ) * ((i:ℝ)/S) = (i:ℕ) by field_simp, Int.ceil_natCast, Int.toNat_natCast,
    min_eq_right hiS, max_eq_right hi1]

lemma starChoice_atom {S i : ℕ} (hi1 : 1 ≤ i) (hiS : i ≤ S) : starChoice S (atom S i) = optI S i := by
  have hS : (0:ℝ) < S := by exact_mod_cast (lt_of_lt_of_le hi1 hiS)
  rw [starChoice, if_pos]
  · rw [atom0, kidx_atom hi1 hiS]
  · rw [atom0, atom1, kidx_atom hi1 hiS]
    unfold gval xs ys; apply le_of_eq; field_simp; ring

lemma starChoice_outside {S : ℕ} (hS : 1 ≤ S) : starChoice S outside = option 0 1 0 := by
  rw [starChoice, if_neg]
  rw [outside0, outside1]
  have : kidx S 0 = 1 := by unfold kidx; simp
  rw [this]; unfold gval; norm_num

lemma sum_star (S n : ℕ) : ∑ j ∈ range n, (2*(S:ℝ)-1-2*j)*(((j:ℝ)+1)^2 - S*(2*j+1)) =
    -(n:ℝ)*(12*S^2*n - 12*S*n^2 - 6*S*n + 3*n^3 + 4*n^2 - 1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma Lreal_mstar {S : ℕ} (hS : 1 ≤ S) :
    Lreal S (mstar S) = (33*(S:ℝ)^3 + 2*S^2 + 1)/(96*S^3) := by
  have hSp : (0:ℝ) < S := by exact_mod_cast hS
  unfold Lreal
  have ho : starChoice S outside = option 0 1 0 := starChoice_outside hS
  have hq0 : (mstar S).q outside 0 = 0 := by show (starChoice S outside).1 0 = 0; rw [ho]; simp [option]
  have hq1 : (mstar S).q outside 1 = 1 := by show (starChoice S outside).1 1 = 1; rw [ho]; simp [option]
  have hs0 : (mstar S).s outside = 0 := by show (starChoice S outside).2 = 0; rw [ho]; simp [option]
  rw [hq0, hq1, hs0]
  have hterm : ∀ j ∈ range S, fw S (j+1) * (utility (mstar S) (atom S (j+1)) -
      (mstar S).q (atom S (j+1)) 0 - (mstar S).q (atom S (j+1)) 1 / 2) =
      (1/(16*(S:ℝ)^4)) * ((2*(S:ℝ)-1-2*j)*(((j:ℝ)+1)^2 - S*(2*j+1))) := by
    intro j hj
    have hj' := mem_range.1 hj
    have hc := starChoice_atom (S := S) (i := j+1) (by omega) (by omega)
    rw [utility_eq_optionUtility, selected_mstar, hc, optI_util, atom0]
    simp only [mstar, hc, optI, option, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold fw gval xs; push_cast; field_simp; ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_star]
  field_simp; ring

/-! ### Applying the algebraic core -/

lemma atom_zero (S : ℕ) : atom S 0 = typeAt 0 0 := by
  simp [atom, xs, ys]

lemma core_apply {S : ℕ} (hS : 2 ≤ S) {N : Mechanism} (hN : Admissible N) :
    Lreal S N ≤ (33*(S:ℝ)^3 + 2*S^2 + 1)/(96*S^3) ∧
    ((33*(S:ℝ)^3 + 2*S^2 + 1)/(96*S^3) ≤ Lreal S N →
      N.q outside 0 = 0 ∧ N.q outside 1 = 1 ∧ N.s outside = 0 ∧
      ∀ j < S, N.q (atom S (j+1)) 1 = 0 ∧ N.q (atom S (j+1)) 0 = (2*(j:ℝ)+1)/(4*S) ∧
        N.s (atom S (j+1)) = ((j:ℝ)+1)*j/(4*(S:ℝ)^2)) := by
  have hc := T41Core.core S hS (fun t => utility N (atom S t)) (fun t => N.q (atom S t) 0)
    (fun t => N.q (atom S t) 1) (fun t => N.s (atom S t)) (N.q outside 0) (N.q outside 1)
    (N.s outside) (by show utility N (atom S 0) = 0; rw [atom_zero]; exact utility_zero hN)
    (fun j _ => by show utility N (atom S (j+1)) = _; rw [utility_eq, atom0, atom1]; unfold xs ys; push_cast; ring)
    (fun j _ => by
      have h := ic_option hN (atom S (j+1)) (atom S j)
      rw [optionUtility_eq, atom0, atom1] at h
      simp only [selected] at h
      unfold xs ys at h; exact h)
    (fun j _ => by
      have h := ic_option hN outside (atom S (j+1))
      rw [optionUtility_eq, atom0, atom1] at h
      simp only [selected] at h
      unfold xs ys at h; push_cast at h; exact h)
    (fun j _ => q_nonneg hN _ _) (q_nonneg hN _ _) (q_le_one hN _ _) (s_nonneg hN _)
  have hL : Lreal S N = 3/4 * ((N.q outside 1 - N.s outside) - N.q outside 0 - N.q outside 1/2) +
      ∑ j ∈ range S, ((2*(S:ℝ)+1-2*((j:ℝ)+1))/(4*(S:ℝ)^2)) *
        (utility N (atom S (j+1)) - N.q (atom S (j+1)) 0 - N.q (atom S (j+1)) 1/2) := by
    unfold Lreal fw; push_cast; rfl
  rw [hL]; exact hc


/-! ### Support of the prior -/

noncomputable def Aset (S : ℕ) : Finset TypeSpace :=
  insert outside ((range S).image (fun j => atom S (j+1)))

lemma atom_inj {S j k : ℕ} (hS : 1 ≤ S) (h : atom S (j+1) = atom S (k+1)) : j = k := by
  have h0 := congrArg (fun v : TypeSpace => ((v 0 : ℝ≥0) : ℝ)) h
  simp only [atom0] at h0
  unfold xs at h0
  have hSp : (S:ℝ) ≠ 0 := by have : (1:ℝ) ≤ S := by exact_mod_cast hS
                             linarith
  field_simp at h0
  exact_mod_cast (by push_cast at h0; linarith : (j:ℝ) = k)

lemma atom_ne_outside {S j : ℕ} (hS : 1 ≤ S) : atom S (j+1) ≠ outside := by
  intro h
  have h0 := congrArg (fun v : TypeSpace => ((v 0 : ℝ≥0) : ℝ)) h
  simp only [atom0, outside0] at h0
  unfold xs at h0
  have hSp : (0:ℝ) < S := by exact_mod_cast hS
  have : (0:ℝ) < ((j+1 : ℕ) : ℝ) / S := by positivity
  linarith

lemma card_Aset {S : ℕ} (hS : 1 ≤ S) : (Aset S).card = S + 1 := by
  unfold Aset
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, card_range]
  · intro j _ k _ h; exact atom_inj hS h
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h
    exact atom_ne_outside hS hj

lemma prior_apply (S : ℕ) (U : Set TypeSpace) :
    prior S U = ENNReal.ofReal (3/4) * U.indicator 1 outside +
      ∑ j ∈ range S, ENNReal.ofReal (fw S (j+1)) * U.indicator 1 (atom S (j+1)) := by
  simp [prior, Measure.add_apply, Measure.coe_finset_sum, Finset.sum_apply, Measure.dirac_apply]

lemma support_eq {S : ℕ} (hS : 1 ≤ S) : priorSupport (prior S) = ↑(Aset S) := by
  ext v
  constructor
  · intro hv
    by_contra hnot
    have hopen : IsOpen ((↑(Aset S) : Set TypeSpace)ᶜ) := (Aset S).finite_toSet.isClosed.isOpen_compl
    apply hv _ hopen hnot
    rw [prior_apply]
    have ho : outside ∉ (↑(Aset S) : Set TypeSpace)ᶜ := by
      simp [Aset]
    have ha : ∀ j ∈ range S, atom S (j+1) ∉ (↑(Aset S) : Set TypeSpace)ᶜ := by
      intro j hj; simp only [Set.mem_compl_iff, not_not, Finset.mem_coe, Aset]
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, hj, rfl⟩)
    rw [Set.indicator_of_notMem ho]
    simp only [mul_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j hj; rw [Set.indicator_of_notMem (ha j hj), mul_zero]
  · intro hv U _ hvU
    rw [prior_apply]
    simp only [Finset.mem_coe, Aset, Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with rfl | ⟨j, hj, rfl⟩
    · rw [Set.indicator_of_mem hvU]
      apply ne_of_gt
      apply lt_of_lt_of_le _ (self_le_add_right _ _)
      simp
    · apply ne_of_gt
      apply lt_of_lt_of_le _ (le_add_self)
      apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => ENNReal.ofReal (fw S (j+1)) *
        U.indicator 1 (atom S (j+1))) (fun _ _ => bot_le) hj)
      simp only [Set.indicator_of_mem hvU, Pi.one_apply, mul_one]
      exact ENNReal.ofReal_pos.2 (fw_pos (mem_range.1 hj))

end T41Aux
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.T41Aux

theorem solution (T : ℕ) (hT : 3 ≤ T) :
    ∃ D : Measure TypeSpace, IsProbabilityMeasure D ∧
      (priorSupport D).Finite ∧ (priorSupport D).ncard = T ∧
      ∃ α : Fin 2 → ℝ, ValidCaps α ∧
        (∃ M : Mechanism, UtilityOptimal D α M) ∧
        ∀ M : Mechanism, UtilityOptimal D α M →
          ∃ e : Fin T ↪ ConsumerMenuComplexity.Independent.Option, ∀ i, e i ∈ nonNullOptions D M := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have hS : 2 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  haveI := prior_prob hS1
  have hsupp := support_eq hS1
  have hAdm := mstar_admissible hS1
  have hγ := Lreal_mstar hS1
  have hopt : LOptimal (prior S) ![1, 1/2] (mstar S) := by
    refine ⟨hAdm, fun N hN => ?_⟩
    rw [lagrangian_prior hN, lagrangian_prior hAdm, EReal.coe_le_coe_iff, hγ]
    exact (core_apply hS hN).1
  have hfin : ∃ l : ℝ, lagrangian (prior S) ![1, 1/2] (mstar S) = (l : EReal) :=
    ⟨_, lagrangian_prior hAdm⟩
  have hcost : ∀ i, 0 < (![1, 1/2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  obtain ⟨hcaps, hUO, hall⟩ := lemma_3_1 (prior S) ![1, 1/2] hcost (mstar S) hopt hfin
  refine ⟨prior S, inferInstance, ?_, ?_, supply (prior S) (mstar S), hcaps, ⟨mstar S, hUO⟩, ?_⟩
  · rw [hsupp]; exact (Aset S).finite_toSet
  · rw [hsupp, Set.ncard_coe_finset, card_Aset hS1]
  · intro M hM
    have hLM := (hall M hM).1
    have hge : Lreal S (mstar S) ≤ Lreal S M := by
      have := hLM.2 _ hAdm
      rwa [lagrangian_prior hAdm, lagrangian_prior hLM.1, EReal.coe_le_coe_iff] at this
    rw [hγ] at hge
    obtain ⟨ha, hb, hp, hj⟩ := (core_apply hS hLM.1).2 hge
    let pt : Fin (S+1) → TypeSpace := fun k => if k.val = 0 then outside else atom S k.val
    have hval : ∀ k : Fin (S+1), (selected M (pt k)).1 0 =
        if k.val = 0 then 0 else (2*((k.val:ℝ)-1)+1)/(4*S) := by
      intro k
      by_cases hk : k.val = 0
      · simp only [pt, hk, if_true]; exact ha
      · obtain ⟨j, hjk⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
        have hjS : j < S := by have := k.isLt; omega
        simp only [pt, hk, if_false]
        rw [hjk]; simp only [selected]; rw [(hj j hjS).2.1]; push_cast; ring
    have hpos : ∀ k : Fin (S+1), k.val ≠ 0 → 0 < (2*((k.val:ℝ)-1)+1)/(4*S) := by
      intro k hk
      have : (1:ℝ) ≤ k.val := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
      have : (0:ℝ) < S := by exact_mod_cast hS1
      apply div_pos <;> linarith
    have hnn : ∀ k, selected M (pt k) ≠ nullOption := by
      intro k hnull
      by_cases hk : k.val = 0
      · have h1 := congrArg (fun o : ConsumerMenuComplexity.Independent.Option => o.1 1) hnull
        have e1 : (selected M (pt k)).1 1 = M.q outside 1 := by
          simp only [pt, hk, if_true, selected]
        try simp only at h1
        rw [e1, hb] at h1; simp [nullOption, option] at h1
      · have h1 := congrArg (fun o : ConsumerMenuComplexity.Independent.Option => o.1 0) hnull
        try simp only at h1
        rw [hval, if_neg hk] at h1
        have := hpos k hk
        have e0 : (nullOption.1 0 : ℝ) = 0 := by simp [nullOption, option]
        rw [e0] at h1
        linarith
    refine ⟨⟨fun k => selected M (pt k), ?_⟩, ?_⟩
    · intro k1 k2 h
      have h0 := congrArg (fun o : ConsumerMenuComplexity.Independent.Option => o.1 0) h
      simp only at h0
      rw [hval, hval] at h0
      apply Fin.ext
      by_cases h1 : k1.val = 0 <;> by_cases h2 : k2.val = 0
      · omega
      · rw [if_pos h1, if_neg h2] at h0; linarith [hpos k2 h2]
      · rw [if_neg h1, if_pos h2] at h0; linarith [hpos k1 h1]
      · rw [if_neg h1, if_neg h2] at h0
        have : (0:ℝ) < S := by exact_mod_cast hS1
        field_simp at h0
        have : (k1.val:ℝ) = k2.val := by linarith
        exact_mod_cast this
    · intro k
      refine ⟨⟨pt k, ?_, rfl⟩, ?_⟩
      · rw [hsupp]
        simp only [pt, Finset.mem_coe, Aset]
        by_cases hk : k.val = 0
        · rw [if_pos hk]; exact Finset.mem_insert_self _ _
        · rw [if_neg hk]
          obtain ⟨j, hjk⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
          have hjS : j < S := by have := k.isLt; omega
          rw [hjk]
          exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, mem_range.2 hjS, rfl⟩)
      · exact fun h => hnn k (Set.mem_singleton_iff.1 h)

-- Prove2me | solution 1 for PauliMixedness.Randomized.correlation_concentrated_uniformity_testing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:58.65113+00:00
-- url     : https://prove2.me/submissions/8bf3bb46-e07b-4597-9e04-817ad090d076

import Theorems.hex_46.hex_54.Thm_PauliMixedness_Randomized_Aux_krawt_base_test
import Theorems.hex_b7.hex_1a.Thm_PauliMixedness_Randomized_Aux_majority_tail

open PauliMixedness.Randomized
open Classical

namespace PMAux.MT24

open Classical

lemma sum_mass_eq_one {α : Type} [Fintype α] (p : PMF α) : ∑ x, mass p x = 1 := by
  unfold mass
  have h : ∑' x, p x = ∑ x, p x := tsum_fintype (L := SummationFilter.unconditional α) _
  rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top p x), ← h, PMF.tsum_coe]; simp

lemma sum_prod_mass {α : Type} [Fintype α] (m : ℕ) (p : PMF α) :
    ∑ X : Fin m → α, ∏ a, mass p (X a) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : α) => mass p x)]
  simp [sum_mass_eq_one]

lemma mass_nonneg {α : Type} (p : PMF α) (x : α) : 0 ≤ mass p x := ENNReal.toReal_nonneg

/-- Repetition factorization. -/
lemma rep_factor {D : Type} [Fintype D] (R : ℕ) (μ : D → ℝ) (g : D → Bool)
    (F : (Fin R → Bool) → ℝ) :
    ∑ z : Fin R → D, (∏ r, μ (z r)) * F (fun r => g (z r)) =
      ∑ c : Fin R → Bool, (∏ r, ∑ d, μ d * (if g d = c r then 1 else 0)) * F c := by
  have h1 : ∀ z : Fin R → D, (∏ r, μ (z r)) * F (fun r => g (z r)) =
      ∑ c : Fin R → Bool, (∏ r, μ (z r) * (if g (z r) = c r then 1 else 0)) * F c := by
    intro z
    rw [Fintype.sum_eq_single (fun r => g (z r))]
    · simp
    · intro c hc
      have : ∃ r, g (z r) ≠ c r := by
        by_contra h; push Not at h; exact hc (funext fun r => (h r).symm)
      obtain ⟨r, hr⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])]; simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.sum_mul]
  congr 1
  exact (Fintype.prod_sum (fun r d => μ d * (if g d = c r then 1 else 0))).symm

lemma total_mass {D : Type} [Fintype D] (μ : D → ℝ) (g : D → Bool) :
    ∑ d, μ d * (if g d = false then 1 else 0) = ∑ d, μ d - ∑ d, μ d * (if g d = true then 1 else 0) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  cases g d <;> simp

end PMAux.MT24

open PMAux.MT24 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ N k : ℕ, 1 ≤ k → k ≤ N →
      ∀ Δ β δ : ℝ, 0 < Δ → Δ ≤ 1 → 0 < β → β ≤ 1 → 0 < δ → δ ≤ 1 →
        (krawtSamples N k Δ β δ : ℝ) ≤
          C * Real.sqrt (N.choose k : ℝ) / (β * Δ) * Real.log (1 / δ) ∧
        1 - δ ≤ 1 - krawtYesProbability (cubeUniform N) k Δ β δ ∧
        ∀ p : PMF (Cube N), WiseCorrelated p Δ k β →
          1 - δ ≤ krawtYesProbability p k Δ β δ := by
  refine ⟨67200, by norm_num, ?_⟩
  intro N k hk1 hkN Δ β δ hΔ hΔ1 hβ hβ1 hδ hδ1
  have hCk : (1 : ℝ) ≤ (N.choose k : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hkN).ne'
  have hlog0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hβΔ : 0 < β * Δ := mul_pos hβ hΔ
  -- general structure of the YES probability
  set m := krawtBatchSize N k Δ β
  set R := krawtRepetitions δ
  let μ : PMF (Cube N) → (Fin m → Cube N) × (Fin m → Cube N) → ℝ :=
    fun p d => (∏ a, mass p (d.1 a)) * (∏ b, mass p (d.2 b))
  let g : (Fin m → Cube N) × (Fin m → Cube N) → Bool :=
    fun d => decide (krawtBaseYes k Δ β d.1 d.2)
  have hμsum : ∀ p, ∑ d, μ p d = 1 := by
    intro p
    rw [Fintype.sum_prod_type]
    simp only [μ, ← Finset.mul_sum, sum_prod_mass, mul_one]
  have hy : ∀ p, ∑ d, μ p d * (if g d = true then 1 else 0) =
      ∑ X : Fin m → Cube N, ∑ Y : Fin m → Cube N,
        (∏ a, mass p (X a)) * (∏ b, mass p (Y b)) *
          (if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0) := by
    intro p
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun Y _ => ?_))
    simp only [μ, g, decide_eq_true_iff]
  have hμ0 : ∀ p d, 0 ≤ μ p d := fun p d =>
    mul_nonneg (Finset.prod_nonneg fun a _ => mass_nonneg p _)
      (Finset.prod_nonneg fun a _ => mass_nonneg p _)
  have hyb : ∀ p, 0 ≤ ∑ d, μ p d * (if g d = true then 1 else 0) ∧
      ∑ d, μ p d * (if g d = true then 1 else 0) ≤ 1 := by
    intro p
    constructor
    · exact Finset.sum_nonneg fun d _ => mul_nonneg (hμ0 p d) (by split_ifs <;> norm_num)
    · calc ∑ d, μ p d * (if g d = true then 1 else 0) ≤ ∑ d, μ p d :=
            Finset.sum_le_sum fun d _ => by
              have := hμ0 p d; split_ifs <;> nlinarith
        _ = 1 := hμsum p
  have hyes : ∀ p : PMF (Cube N), krawtYesProbability p k Δ β δ =
      ∑ z : Fin R → (Fin m → Cube N) × (Fin m → Cube N), (∏ r, μ p (z r)) *
        krawtDecision N k Δ β δ z := by
    intro p
    unfold krawtYesProbability
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rfl
  by_cases hδh : 1 / 2 ≤ δ
  · have hδh' : (2 : ℝ)⁻¹ ≤ δ := by linarith
    have hR0 : R = 0 := by simp [R, krawtRepetitions, hδh']
    have hdec : ∀ z, krawtDecision N k Δ β δ z = 1 / 2 := fun z => by
      simp [krawtDecision, hδh']
    have hhalf : ∀ p : PMF (Cube N), krawtYesProbability p k Δ β δ = 1 / 2 := by
      intro p
      rw [hyes p]
      simp_rw [hdec, ← Finset.sum_mul]
      rw [← Fintype.prod_sum (fun (_ : Fin R) d => μ p d)]
      simp [hμsum]
    refine ⟨?_, ?_, ?_⟩
    · have : krawtSamples N k Δ β δ = 0 := by
        unfold krawtSamples; rw [show krawtRepetitions δ = 0 from hR0]; simp
      rw [this]; push_cast
      apply mul_nonneg _ hlog0
      exact div_nonneg (by positivity) hβΔ.le
    · rw [hhalf]; linarith
    · intro p _; rw [hhalf]; linarith
  push Not at hδh
  have hdec : ∀ z : Fin R → (Fin m → Cube N) × (Fin m → Cube N),
      krawtDecision N k Δ β δ z =
        (if R < 2 * (Finset.univ.filter (fun r => (fun r => g (z r)) r = true)).card
          then (1 : ℝ) else 0) := by
    intro z
    unfold krawtDecision
    rw [if_neg (by linarith)]
    simp only [g, decide_eq_true_iff]
    rfl
  have hmain : ∀ p : PMF (Cube N), krawtYesProbability p k Δ β δ =
      ∑ c : Fin R → Bool,
        (∏ r, if c r then ∑ d, μ p d * (if g d = true then 1 else 0)
          else 1 - ∑ d, μ p d * (if g d = true then 1 else 0)) *
        (if R < 2 * (Finset.univ.filter (fun r => c r = true)).card then (1 : ℝ) else 0) := by
    intro p
    rw [hyes p]
    simp_rw [hdec]
    rw [rep_factor R (μ p) g (fun c =>
      if R < 2 * (Finset.univ.filter (fun r => c r = true)).card then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    congr 1
    refine Finset.prod_congr rfl (fun r _ => ?_)
    cases c r
    · simp only [Bool.false_eq_true, if_false]
      rw [total_mass, hμsum]
    · simp
  have hMT := PauliMixedness.Randomized.Aux.majority_tail δ hδ hδh
  have hBT := PauliMixedness.Randomized.Aux.krawt_base_test N k hk1 hkN Δ β hΔ hΔ1 hβ hβ1
  refine ⟨?_, ?_, ?_⟩
  · -- sample bound
    have hR : (R : ℝ) ≤ 21 * Real.log (1 / δ) := by
      have hRe : R = 2 * ⌈8 * Real.log (1 / δ)⌉₊ + 1 := by
        simp only [R, krawtRepetitions]; rw [if_neg (by linarith)]
      have hL2 : Real.log 2 ≤ Real.log (1 / δ) := by
        apply Real.log_le_log (by norm_num)
        rw [le_div_iff₀ hδ]; linarith
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      rw [hRe]; push_cast
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * Real.log (1 / δ) by linarith)
      nlinarith
    set x := 400 * Real.sqrt (2 * (N.choose k : ℝ)) / (β * Δ) with hx
    have hx1 : 1 ≤ x := by
      rw [hx, le_div_iff₀ hβΔ]
      have : (1 : ℝ) ≤ Real.sqrt (2 * (N.choose k : ℝ)) := by
        rw [Real.one_le_sqrt]; linarith
      nlinarith [mul_le_mul hβ1 hΔ1 hΔ.le zero_le_one]
    have hm : (m : ℝ) ≤ 2 * x := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)
      simp only [m, krawtBatchSize]; rw [← hx]; linarith
    have hsq : Real.sqrt (2 * (N.choose k : ℝ)) ≤ 2 * Real.sqrt (N.choose k : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have hS : (krawtSamples N k Δ β δ : ℝ) = 2 * (m : ℝ) * R := by
      simp [krawtSamples, m, R]
    rw [hS]
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    calc 2 * (m : ℝ) * R ≤ 2 * (2 * x) * (21 * Real.log (1 / δ)) := by
          apply mul_le_mul (by linarith) hR hR0 (by linarith)
      _ = 84 * (400 * Real.sqrt (2 * (N.choose k : ℝ))) / (β * Δ) * Real.log (1 / δ) := by
          rw [hx]; ring
      _ ≤ 84 * (400 * (2 * Real.sqrt (N.choose k : ℝ))) / (β * Δ) * Real.log (1 / δ) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          apply div_le_div_of_nonneg_right _ hβΔ.le
          nlinarith
      _ = 67200 * Real.sqrt (N.choose k : ℝ) / (β * Δ) * Real.log (1 / δ) := by ring
  · have hu := (hBT (cubeUniform N)).1 rfl
    rw [← hy] at hu
    have h := (hMT _ (hyb _).1 (hyb _).2).1 hu
    rw [hmain]; linarith
  · intro p hp
    have hw := (hBT p).2 hp
    rw [← hy] at hw
    have h := (hMT _ (hyb _).1 (hyb _).2).2 hw
    rw [hmain]; linarith

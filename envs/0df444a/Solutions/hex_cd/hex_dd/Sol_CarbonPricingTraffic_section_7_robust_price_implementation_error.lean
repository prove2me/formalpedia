-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_price_implementation_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:12:02.005835+00:00
-- url     : https://prove2.me/submissions/68f242c5-6f07-4793-afad-f7c54fa00dd0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (l l' : ℝ) (x y : N.Flow)
    (hx : x ∈ N.WE1 τ g l) (hy : y ∈ N.WE1 τ g l') :
    μ * |N.G1 g y - N.G1 g x| ≤ |l' - l| * ∑ ip, g ip ^ 2 ∧
    (l ≤ l' → N.G1 g y ≤ N.G1 g x) ∧
    ∀ ρ δ B : ℝ, 0 ≤ ρ → l - ρ ≤ l' → ρ * ∑ ip, g ip ^ 2 ≤ μ * δ → N.G1 g x ≤ B - δ →
      N.G1 g y ≤ B := by
  obtain ⟨h1, -⟩ := lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm (fun _ : Unit => g)
    (fun _ => l) (fun _ => l') x y hx hy
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  change μ * ∑ ip, (y ip - x ip) ^ 2 ≤ -((l' - l) * (N.G1 g y - N.G1 g x)) at h1
  set Δ := N.G1 g y - N.G1 g x with hΔ
  set S := ∑ ip, (y ip - x ip) ^ 2
  set K := ∑ ip, g ip ^ 2
  have hK : 0 ≤ K := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hcs : Δ ^ 2 ≤ K * S := by
    have hd : Δ = ∑ ip, g ip * (y ip - x ip) := by
      simp only [hΔ, Inst.G1, ← Finset.sum_sub_distrib, mul_sub]
    rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- key inequality: μ Δ² ≤ K (l - l') Δ
  have key : μ * Δ ^ 2 ≤ K * ((l - l') * Δ) := by
    calc μ * Δ ^ 2 ≤ μ * (K * S) := mul_le_mul_of_nonneg_left hcs hμ.le
      _ = K * (μ * S) := by ring
      _ ≤ K * ((l - l') * Δ) := mul_le_mul_of_nonneg_left (by linarith) hK
  have hmono : l ≤ l' → Δ ≤ 0 := by
    intro hll
    by_contra hpos
    push_neg at hpos
    have : μ * Δ ^ 2 ≤ 0 := key.trans (mul_nonpos_of_nonneg_of_nonpos hK
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le))
    have : 0 < μ * Δ ^ 2 := by positivity
    linarith
  refine ⟨?_, fun hll => by linarith [hmono hll], ?_⟩
  · -- two-sided Lipschitz bound
    rcases eq_or_ne Δ 0 with h0 | h0
    · rw [h0, abs_zero, mul_zero]; positivity
    · have hpos : 0 < |Δ| := abs_pos.mpr h0
      have : μ * |Δ| * |Δ| ≤ |l' - l| * K * |Δ| := by
        calc μ * |Δ| * |Δ| = μ * Δ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
          _ ≤ K * ((l - l') * Δ) := key
          _ ≤ K * |(l - l') * Δ| := mul_le_mul_of_nonneg_left (le_abs_self _) hK
          _ = |l' - l| * K * |Δ| := by rw [abs_mul, abs_sub_comm]; ring
      exact le_of_mul_le_mul_right this hpos
  · intro ρ δ B hρ0' hρ hm hxB
    by_cases hΔ0 : Δ ≤ 0
    · have hδ : 0 ≤ δ := by
        by_contra hneg; push_neg at hneg
        have : 0 ≤ ρ * K := mul_nonneg hρ0' hK
        nlinarith
      linarith
    · push_neg at hΔ0
      have hll : l' < l := by
        by_contra hc; push_neg at hc; linarith [hmono hc]
      have hρ0 : l - l' ≤ ρ := by linarith
      have : μ * Δ ^ 2 ≤ μ * δ * Δ := by
        calc μ * Δ ^ 2 ≤ K * ((l - l') * Δ) := key
          _ = (l - l') * K * Δ := by ring
          _ ≤ ρ * K * Δ := by
              apply mul_le_mul_of_nonneg_right _ hΔ0.le
              exact mul_le_mul_of_nonneg_right hρ0 hK
          _ ≤ μ * δ * Δ := mul_le_mul_of_nonneg_right hm hΔ0.le
      have : Δ ≤ δ := by
        have h2 : μ * Δ * Δ ≤ μ * δ * Δ := by nlinarith
        have := le_of_mul_le_mul_right h2 hΔ0
        exact le_of_mul_le_mul_left this hμ
      linarith

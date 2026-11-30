-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem42
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:45.27881+00:00
-- url     : https://prove2.me/submissions/defc7396-8598-4ef8-8e33-f48f1dfef292

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_b4.hex_c7.Def_NegativeDP_Stationary_Model
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)
open NegativeDP.Stationary (switchAt prefixPlan IsSemiMarkov IsMarkov IsRandomSemiMarkov IsRandomMarkov)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 4.2 (p. 877), discounted case: if `I(π^nσ) ≥ I(σ)` for all `n ≥ n₀`, then
`I(π) ≥ I(σ)`. Here `π^nσ = switchAt π n σ` follows `π` for `n` stages, then `σ`. The negative
case is the published `NegativeDP.Stationary.theorem42`. -/
theorem solution (P : Problem S A) (π σ : Plan (S := S) (A := A))
    (h : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s, I P σ s ≤ I P (switchAt π n σ) s) :
    ∀ s, I P σ s ≤ I P π s := by
      have hprob : ∀ (τ : Plan (S := S) (A := A)) (s : S) (k : ℕ),
          IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P τ s k) := by
        intro τ s k
        induction k with
        | zero =>
          simp only [DiscountedDP.Stationary.historyLaw]
          exact Measure.dirac.isProbabilityMeasure
        | succ k ih =>
          have := τ.κ_markov k
          have := P.q_markov
          have : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P k) := by
            unfold DiscountedDP.Stationary.nextKernel; infer_instance
          simp only [DiscountedDP.Stationary.historyLaw]
          apply Measure.isProbabilityMeasure_map
          apply Measurable.aemeasurable
          fun_prop
      have hstageprob : ∀ (τ : Plan (S := S) (A := A)) (s : S) (k : ℕ),
          IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P τ s k) := by
        intro τ s k
        have := τ.κ_markov k
        have := P.q_markov
        have := hprob τ s k
        have : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P k) := by
          unfold DiscountedDP.Stationary.nextKernel; infer_instance
        simp only [DiscountedDP.Stationary.stageLaw]
        infer_instance
      obtain ⟨C, hC⟩ := P.r_bounded
      have hbound : ∀ (τ : Plan (S := S) (A := A)) (s : S) (k : ℕ),
          |DiscountedDP.Stationary.stageReward P τ s k| ≤ C := by
        intro τ s k
        have := hstageprob τ s k
        have h1 := norm_integral_le_of_norm_le_const (μ := DiscountedDP.Stationary.stageLaw P τ s k)
          (f := fun x => P.r (x.1.1.2, x.1.2, x.2)) (C := C)
          (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC _))
        simpa [DiscountedDP.Stationary.stageReward, Real.norm_eq_abs] using h1
      have hhist : ∀ (n : ℕ) (s : S) (k : ℕ), k ≤ n →
          DiscountedDP.Stationary.historyLaw P (switchAt π n σ) s k =
            DiscountedDP.Stationary.historyLaw P π s k := by
        intro n s k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hκ : (switchAt π n σ).κ k = π.κ k := by
            simp [switchAt, show k < n by omega]
          simp only [DiscountedDP.Stationary.historyLaw]
          rw [ih (by omega), hκ]
      have hsr : ∀ (n : ℕ) (s : S) (k : ℕ), k < n →
          DiscountedDP.Stationary.stageReward P (switchAt π n σ) s k =
            DiscountedDP.Stationary.stageReward P π s k := by
        intro n s k hk
        have hκ : (switchAt π n σ).κ k = π.κ k := by
          simp [switchAt, hk]
        simp only [DiscountedDP.Stationary.stageReward, DiscountedDP.Stationary.stageLaw]
        rw [hhist n s k hk.le, hκ]
      have hβ0 : 0 ≤ P.β := P.β_nonneg
      have hβ1 : P.β < 1 := P.β_lt_one
      have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (Classical.arbitrary _))
      have hgeom : Summable (fun k : ℕ => P.β ^ k) := summable_geometric_of_lt_one hβ0 hβ1
      have hsum : ∀ (τ : Plan (S := S) (A := A)) (s : S),
          Summable (fun k => P.β ^ k * DiscountedDP.Stationary.stageReward P τ s k) := by
        intro τ s
        refine Summable.of_norm_bounded (g := fun k => C * P.β ^ k) (hgeom.mul_left C) ?_
        intro k
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg hβ0, mul_comm]
        exact mul_le_mul_of_nonneg_right (hbound τ s k) (pow_nonneg hβ0 k)
      have key : ∀ (n : ℕ) (s : S),
          I P (switchAt π n σ) s ≤ I P π s + 2 * C * P.β ^ n * (1 - P.β)⁻¹ := by
        intro n s
        set D : ℕ → ℝ := fun k => P.β ^ k * DiscountedDP.Stationary.stageReward P (switchAt π n σ) s k
          - P.β ^ k * DiscountedDP.Stationary.stageReward P π s k with hD
        have hDs : Summable D := (hsum _ s).sub (hsum π s)
        have hdiff : I P (switchAt π n σ) s - I P π s = ∑' k, D k := by
          simp only [DiscountedDP.Stationary.I, hD]
          rw [(hsum _ s).tsum_sub (hsum π s)]
        have hshift := hDs.sum_add_tsum_nat_add n
        have hzero : ∑ i ∈ Finset.range n, D i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          simp only [hD, hsr n s i (Finset.mem_range.mp hi), sub_self]
        have hle : ∑' k, D (k + n) ≤ ∑' k, (2 * C * P.β ^ n) * P.β ^ k := by
          apply Summable.tsum_le_tsum _ ((summable_nat_add_iff n).mpr hDs) (hgeom.mul_left _)
          intro k
          simp only [hD]
          have h1 := hbound (switchAt π n σ) s (k + n)
          have h2 := hbound π s (k + n)
          have hp : 0 ≤ P.β ^ (k + n) := pow_nonneg hβ0 _
          rw [← mul_sub, pow_add]
          have h3 : DiscountedDP.Stationary.stageReward P (switchAt π n σ) s (k + n) -
              DiscountedDP.Stationary.stageReward P π s (k + n) ≤ 2 * C := by
            rw [abs_le] at h1 h2; linarith
          rw [pow_add] at hp
          calc P.β ^ k * P.β ^ n * (DiscountedDP.Stationary.stageReward P (switchAt π n σ) s (k + n) -
              DiscountedDP.Stationary.stageReward P π s (k + n)) ≤ P.β ^ k * P.β ^ n * (2 * C) :=
                mul_le_mul_of_nonneg_left h3 hp
            _ = 2 * C * P.β ^ n * P.β ^ k := by ring
        rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1] at hle
        linarith
      intro s
      obtain ⟨n₀, hn₀⟩ := h
      have ht : Tendsto (fun n : ℕ => I P π s + 2 * C * P.β ^ n * (1 - P.β)⁻¹) atTop
          (𝓝 (I P π s + 2 * C * 0 * (1 - P.β)⁻¹)) := by
        have := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
        exact tendsto_const_nhds.add ((this.const_mul (2 * C)).mul_const _)
      simp only [mul_zero, zero_mul, add_zero] at ht
      refine ge_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      exact (hn₀ n hn s).trans (key n s)

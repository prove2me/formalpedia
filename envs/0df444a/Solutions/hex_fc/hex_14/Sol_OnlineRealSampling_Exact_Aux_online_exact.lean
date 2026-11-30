-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.online_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:39:01.181781+00:00
-- url     : https://prove2.me/submissions/25b54f09-ab8e-4533-a4b9-803666eab97e

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_1d.hex_53.Thm_OnlineRealSampling_Exact_Aux_online_law

open MeasureTheory
open scoped ENNReal

open OnlineRealSampling.Exact

namespace F12OE

instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp only [fairBit, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num) |>.trans (by norm_num)

instance coin_prob : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

lemma stepMeasure_univ (m : ℕ) (hm : 1 ≤ m) : stepMeasure m Set.univ = 1 := by
  unfold stepMeasure
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := coinMeasure), mul_one]
  simp only [uniformNat, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : m ≠ 0)) (ENNReal.natCast_ne_top m)

/-- If `∫⁻ 1_S = A`, `∫⁻ 1_{S'} = B` with `S, S'` disjoint and `A + B = 1` (probability measure),
then `μ S = A`, without any measurability of `S`. -/
lemma measure_eq_of_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S S' : Set α) (hd : Disjoint S S') (A B : ℝ≥0∞)
    (hA : ∫⁻ a, S.indicator 1 a ∂μ = A) (hB : ∫⁻ a, S'.indicator 1 a ∂μ = B) (hAB : A + B = 1) :
    μ S = A := by
  apply le_antisymm
  · obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq μ (S'.indicator 1)
    have hg1 : ∀ a, g a ≤ 1 := fun a => (hgle a).trans (by
      by_cases h : a ∈ S' <;> simp [h])
    have hSsub : S ⊆ {a | g a = 0} := by
      intro a ha
      have : a ∉ S' := fun h' => Set.disjoint_left.mp hd ha h'
      have := hgle a
      simp only [Set.indicator_of_notMem ‹a ∉ S'›] at this
      exact le_antisymm this bot_le
    have hmeas : MeasurableSet {a | g a = 0} := hg (measurableSet_singleton 0)
    have hBle : B ≤ μ {a | g a = 0}ᶜ := by
      rw [← hB, hgeq]
      calc ∫⁻ a, g a ∂μ ≤ ∫⁻ a, ({a | g a = 0}ᶜ).indicator 1 a ∂μ := by
            apply lintegral_mono; intro a
            by_cases h : g a = 0
            · simp [h]
            · have : a ∈ ({a | g a = 0}ᶜ : Set α) := h
              simp only [Set.indicator_of_mem this, Pi.one_apply]; exact hg1 a
        _ = μ {a | g a = 0}ᶜ := lintegral_indicator_one hmeas.compl
    have hsum : μ {a | g a = 0} + μ {a | g a = 0}ᶜ = 1 := by
      rw [measure_add_measure_compl hmeas, measure_univ]
    have hBfin : B ≠ ⊤ := by
      intro h; rw [h] at hAB; simp at hAB
    calc μ S ≤ μ {a | g a = 0} := measure_mono hSsub
      _ ≤ A := by
        apply ENNReal.le_of_add_le_add_right hBfin
        rw [hAB, ← hsum]; gcongr
  · rw [← hA]
    calc ∫⁻ a, S.indicator 1 a ∂μ ≤ ∫⁻ a, (toMeasurable μ S).indicator 1 a ∂μ := by
          apply lintegral_mono; intro a
          by_cases h : a ∈ S
          · simp [h, subset_toMeasurable μ S h]
          · simp [h]
      _ = μ S := by rw [lintegral_indicator_one (measurableSet_toMeasurable μ S),
          measure_toMeasurable]

end F12OE

open F12OE in
theorem solution (w : ℕ) (ε : ℝ) (Ξ : Type) (env : Ξ → List ℕ → CDFOracle)
    (hv : ∀ ξ h, (env ξ h).Valid) (ξ : Ξ) (n : ℕ) :
    coinMeasure {ω | outputs w ε env ξ ω n = none} = 0 ∧
      ∀ xs : List ℕ, xs.length = n →
        coinMeasure {ω | outputs w ε env ξ ω n = some xs} =
          ∏ i ∈ Finset.range n, ENNReal.ofReal (pmf (env ξ (xs.take i)).F (xs.getD i 0)) := by
  obtain ⟨c, h0, hc, hsum, hG⟩ := Aux.online_law w ε (env ξ) (hv ξ) n
  have hnone : {ω | outputs w ε env ξ ω n = none} = {ω | onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n = none} := by
    ext ω; simp [outputs]
  refine ⟨hnone ▸ h0, ?_⟩
  intro xs hxs
  have hcm : ∀ xs' m, c xs' m * stepMeasure m Set.univ = c xs' m := by
    intro xs' m
    by_cases h : c xs' m = 0
    · simp [h]
    · rw [stepMeasure_univ m (hc xs' m h).2.1, mul_one]
  -- generic evaluation of the formula for G depending only on the history
  have hEval : ∀ φ : List ℕ → ℝ≥0∞,
      ∫⁻ ω, (match onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with
        | none => (0:ℝ≥0∞)
        | some st => φ (st.recs.map (fun r : IterRecord => r.X))) ∂coinMeasure =
        ∑' xs', φ xs' * ∑' m, c xs' m := by
    intro φ
    have := hG (fun xs' _ _ => φ xs') (fun _ _ => measurable_const)
    refine this.trans ?_
    congr 1; ext xs'
    rw [← ENNReal.tsum_mul_left]
    congr 1; ext m
    rw [lintegral_const, mul_left_comm, hcm]
  set A := ∑' m, c xs m with hA
  have hS : ∀ ω, {ω | outputs w ε env ξ ω n = some xs}.indicator 1 ω =
      (match onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with
        | none => (0:ℝ≥0∞)
        | some st => (fun xs' => if xs' = xs then (1:ℝ≥0∞) else 0) (st.recs.map (fun r : IterRecord => r.X))) := by
    intro ω
    rcases hRω : onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with _ | st
    · have : outputs w ε env ξ ω n = none := by simp [outputs, hRω]
      simp [Set.indicator, this]
    · have : outputs w ε env ξ ω n = some (st.recs.map (fun r : IterRecord => r.X)) := by
        simp [outputs, hRω]
      by_cases h : st.recs.map (fun r : IterRecord => r.X) = xs
      · simp [Set.indicator, this, h]
      · simp [Set.indicator, this, h]
  set S' := {ω | ∃ st, onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n = some st ∧ st.recs.map (fun r : IterRecord => r.X) ≠ xs} with hS'
  have hS'f : ∀ ω, S'.indicator 1 ω =
      (match onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with
        | none => (0:ℝ≥0∞)
        | some st => (fun xs' => if xs' = xs then (0:ℝ≥0∞) else 1) (st.recs.map (fun r : IterRecord => r.X))) := by
    intro ω
    rcases hRω : onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with _ | st
    · simp [Set.indicator, hS', hRω]
    · by_cases h : st.recs.map (fun r : IterRecord => r.X) = xs
      · simp [Set.indicator, hS', hRω, h]
      · simp [Set.indicator, hS', hRω, h]
  have hT : ∑' xs', ∑' m, c xs' m = 1 := by
    have h1 := hEval (fun _ => 1)
    simp only [one_mul] at h1
    rw [← h1]
    have : (fun ω => (match onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with
        | none => (0:ℝ≥0∞)
        | some st => (fun _ : List ℕ => (1:ℝ≥0∞)) (st.recs.map (fun r : IterRecord => r.X)))) =ᵐ[coinMeasure]
        fun _ => 1 := by
      have hn : ∀ᵐ ω ∂coinMeasure, onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n ≠ none := by
        rw [ae_iff]; simpa using h0
      filter_upwards [hn] with ω hω
      rcases hRω : onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with _ | st
      · exact absurd hRω hω
      · rfl
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, one_mul]
  have hsplit := ENNReal.tsum_eq_add_tsum_ite (f := fun xs' => ∑' m, c xs' m) xs
  have hAeq := hEval (fun xs' => if xs' = xs then 1 else 0)
  have hBeq := hEval (fun xs' => if xs' = xs then 0 else 1)
  have hA' : ∑' xs', (if xs' = xs then (1:ℝ≥0∞) else 0) * ∑' m, c xs' m = A := by
    rw [tsum_eq_single xs]
    · simp [hA]
    · intro b hb; simp [hb]
  have hB' : ∑' xs', (if xs' = xs then (0:ℝ≥0∞) else 1) * ∑' m, c xs' m =
      ∑' xs', if xs' = xs then 0 else ∑' m, c xs' m := by
    congr 1; ext xs'; split_ifs <;> simp
  rw [← hsum xs hxs]
  refine measure_eq_of_lintegral coinMeasure _ S' ?_ A
    (∑' xs', if xs' = xs then 0 else ∑' m, c xs' m) ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro ω hω ⟨st, hst, hne⟩
    simp only [Set.mem_ofPred_eq, outputs, hst, Option.map_some, Option.some.injEq] at hω
    exact hne hω
  · exact (lintegral_congr (fun ω => hS ω)).trans (hAeq.trans hA')
  · exact (lintegral_congr (fun ω => hS'f ω)).trans (hBeq.trans hB')
  · rw [← hT, hsplit]; congr 1; congr 1; funext x; split_ifs <;> rfl

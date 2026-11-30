-- Prove2me | solution 1 for MetricTSPSublinear.lemma_9_9_accuracy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:28:36.161883+00:00
-- url     : https://prove2.me/submissions/7972b5a0-cfc9-4f62-9264-146a0fb3a2ae

import Mathlib

open MeasureTheory ProbabilityTheory Finset

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (k : ℕ) (hk : 0 < k) (X : ℕ → Ω → ℝ)
    (N μ m ε : ℝ) (hN : 0 < N) (hε : 0 < ε)
    (hind : ProbabilityTheory.iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 2 * m / N) (hm : μ / 2 ≤ m ∧ m ≤ μ) :
    P.real {ω | ¬ (μ / 2 - ε * N ≤ N / (2 * k) * (∑ i ∈ Finset.range k, X i ω) - ε * N / 2 ∧
        N / (2 * k) * (∑ i ∈ Finset.range k, X i ω) - ε * N / 2 ≤ μ)}
      ≤ 2 * Real.exp (-2 * k * ε ^ 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set q : ℝ := 2 * m / N with hq
  set t : ℝ := k * ε with ht
  have ht0 : 0 ≤ t := by positivity
  set Y : ℕ → Ω → ℝ := fun i ω => X i ω - q with hY
  set c : NNReal := (2 ^ 2)⁻¹ with hc
  have hcR : (c : ℝ) = 1 / 4 := by
    simp only [hc, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]; norm_num
  have hsubG : ∀ i, HasSubgaussianMGF (Y i) c P := by
    intro i
    have := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := X i) (a := 0) (b := 1)
      (hmeas i).aemeasurable (Filter.Eventually.of_forall fun ω => by
        rcases hbin i ω with h | h <;> rw [h] <;> norm_num)
    simpa [hY, hmean i, hq] using this
  have hindY : iIndepFun Y P := hind.comp (fun _ x => x - q) (fun _ => measurable_id.sub_const _)
  have hindN : iIndepFun (fun i => -Y i) P :=
    hind.comp (fun _ x => -(x - q)) (fun _ => (measurable_id.sub_const _).neg)
  have hexp : Real.exp (-t ^ 2 / (2 * k * c)) = Real.exp (-2 * k * ε ^ 2) := by
    congr 1; rw [hcR, ht]; field_simp; ring
  have h1 : P.real {ω | t ≤ ∑ i ∈ range k, Y i ω} ≤ Real.exp (-2 * k * ε ^ 2) := by
    rw [← hexp]; exact HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindY (fun i _ => hsubG i) ht0
  have h2 : P.real {ω | t ≤ ∑ i ∈ range k, (-Y i) ω} ≤ Real.exp (-2 * k * ε ^ 2) := by
    rw [← hexp]; exact HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindN (fun i _ => (hsubG i).neg) ht0
  have hsub : {ω | ¬ (μ / 2 - ε * N ≤ N / (2 * k) * (∑ i ∈ range k, X i ω) - ε * N / 2 ∧
        N / (2 * k) * (∑ i ∈ range k, X i ω) - ε * N / 2 ≤ μ)} ⊆
      {ω | t ≤ ∑ i ∈ range k, Y i ω} ∪ {ω | t ≤ ∑ i ∈ range k, (-Y i) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    obtain ⟨hlt1, hlt2⟩ := hcon
    have hsY : ∑ i ∈ range k, Y i ω = ∑ i ∈ range k, X i ω - k * q := by
      simp [hY, sum_sub_distrib]
    have hsN : ∑ i ∈ range k, (-Y i) ω = -(∑ i ∈ range k, X i ω - k * q) := by
      simp [hY, sum_sub_distrib]
    rw [hsY] at hlt1; rw [hsN] at hlt2
    set S := ∑ i ∈ range k, X i ω
    -- est - m = N/(2k) * (S - k q)
    have hest : N / (2 * k) * S - m = N / (2 * k) * (S - k * q) := by
      rw [hq]; field_simp
    have hb1 : N / (2 * k) * (S - k * q) < ε * N / 2 := by
      have : N / (2 * k) * (S - k * q) < N / (2 * k) * t :=
        mul_lt_mul_of_pos_left hlt1 (by positivity)
      calc _ < N / (2 * k) * t := this
        _ = ε * N / 2 := by rw [ht]; field_simp
    have hb2 : -(ε * N / 2) < N / (2 * k) * (S - k * q) := by
      have : N / (2 * k) * (-(S - k * q)) < N / (2 * k) * t :=
        mul_lt_mul_of_pos_left hlt2 (by positivity)
      have e2 : N / (2 * k) * t = ε * N / 2 := by rw [ht]; field_simp
      linarith
    apply hω
    constructor <;> nlinarith [hm.1, hm.2, hest, hb1, hb2, mul_pos hε hN]
  calc _ ≤ P.real ({ω | t ≤ ∑ i ∈ range k, Y i ω} ∪ {ω | t ≤ ∑ i ∈ range k, (-Y i) ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ ∑ i ∈ range k, Y i ω} + P.real {ω | t ≤ ∑ i ∈ range k, (-Y i) ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * k * ε ^ 2) := by linarith

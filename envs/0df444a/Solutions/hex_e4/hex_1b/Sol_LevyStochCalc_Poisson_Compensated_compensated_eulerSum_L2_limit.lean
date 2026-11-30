-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.compensated_eulerSum_L2_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:56:36.856646+00:00
-- url     : https://prove2.me/submissions/eab109b4-52ef-4dd7-bfca-a13f1391b431

import Definitions.hex_a0.hex_a3.Def_LevyStochCalc_Poisson_CompensatedDensityLimit_F000
import Definitions.hex_33.hex_7c.Def_LevyStochCalc_Poisson_CompensatedDensityLimit_F002
import Theorems.hex_d3.hex_7a.Thm_LevyStochCalc_Poisson_Compensated_eulerStepIntegral_cauchy_le
import Theorems.hex_c2.hex_42.Thm_LevyStochCalc_Poisson_Compensated_exists_markEval_L2_tendsto
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace LevyStochCalc.Poisson.Compensated
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]
theorem _root_.solution
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration N ℱ) {T : ℝ} (hT : 0 < T) (φ
      : Ω → ℝ → E → ℝ)
    (h_meas : Measurable (fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2))
    (h_progMeas : Probability.MarkedProgressivelyMeasurable ℱ φ)
    {M : ℝ} (hM : ∀ ω s e, |φ ω s e| ≤ M)
    {S : Set E} (hS : MeasurableSet S) (hSfin : ν S ≠ ⊤)
    (hSupp : ∀ ω e, e ∉ S → ∀ u, φ ω u e = 0) :
    ∃ (Ki : (n : ℕ) → Fin (2 ^ n) → ℕ)
      (Bi : (n : ℕ) → (i : Fin (2 ^ n)) → Fin (Ki n i) → Set E)
      (ci : (n : ℕ) → (i : Fin (2 ^ n)) → Fin (Ki n i) → Ω → ℝ) (F : Ω → ℝ),
      MeasureTheory.MemLp F 2 P ∧
      Filter.Tendsto (fun n => MeasureTheory.eLpNorm
        ((fun ω => ∑ i : Fin (2 ^ n), ∑ k, ci n i k ω
          * N.compensated (Set.Ioc (dyadicPartition T n i.castSucc)
              (dyadicPartition T n i.succ) ×ˢ Bi n i k) ω) - F) 2 P) Filter.atTop (nhds 0) := by
  classical
  obtain ⟨Ki, Bi, ci, hBim, hBiS, hcia, hcib, htend⟩ :=
    exists_markEval_L2_tendsto N ℱ hT φ h_meas h_progMeas hM hS hSfin hSupp
  have hcim : ∀ n i k, Measurable (ci n i k) := fun n i k =>
    (hcia n i k).measurable.mono (ℱ.le _) le_rfl
  set I : ℕ → Ω → ℝ := fun n ω => ∑ i : Fin (2 ^ n), ∑ k, ci n i k ω
    * N.compensated (Set.Ioc (dyadicPartition T n i.castSucc)
        (dyadicPartition T n i.succ) ×ˢ Bi n i k) ω with hI
  have hImem : ∀ n, MeasureTheory.MemLp (I n) 2 P := fun n =>
    eulerStepIntegral_memLp N (dyadicPartition T n) (Bi n) (ci n) (hBim n)
      (fun i k => ne_top_of_le_ne_top hSfin (measure_mono (hBiS n i k))) (hcib n) (hcim n)
  set Aφ : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
    (‖φ ω s e - ∑ i : Fin (2 ^ n),
      (Set.Ioc (dyadicPartition T n i.castSucc) (dyadicPartition T n i.succ)).indicator
        (fun _ => (1 : ℝ)) s * ∑ k, ci n i k ω * (Bi n i k).indicator (fun _ => (1 : ℝ)) e‖₊
      : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P with hAφ
  have hcauchy : CauchySeq (fun n => (hImem n).toLp (I n)) := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · exact ⟨0, fun m _ n _ => by rw [hε_top]; exact lt_top_iff_ne_top.mpr (edist_ne_top _ _)⟩
    set δ : ℝ≥0∞ := ε ^ (2 : ℝ) / 4 with hδ
    have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.rpow_pos hε hε_top).ne' (by norm_num)
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (htend (Iio_mem_nhds hδ_pos))
    refine ⟨N0, fun m hm n hn => ?_⟩
    rw [MeasureTheory.Lp.edist_toLp_toLp]
    have hsq : MeasureTheory.eLpNorm (I m - I n) 2 P ^ (2 : ℝ) < ε ^ (2 : ℝ) := by
      rw [eLpNorm_two_rpow_eq_lintegral_sq]
      have hle : ∫⁻ ω, (‖(I m - I n) ω‖₊ : ℝ≥0∞) ^ 2 ∂P ≤ 2 * Aφ m + 2 * Aφ n := by
        change ∫⁻ ω, (‖I m ω - I n ω‖₊ : ℝ≥0∞) ^ 2 ∂P ≤ 2 * Aφ m + 2 * Aφ n
        rcases le_total m n with hmn | hnm
        · exact eulerStepIntegral_cauchy_le N ℱ hℱ hT φ h_meas hS hSfin hmn (Bi m) (Bi n) (ci m)
            (ci n)
            (hBim m) (hBim n) (hBiS m) (hBiS n) (hcib m) (hcib n) (hcim m) (hcim n)
            (hcia m) (hcia n)
        · rw [show (fun ω => (‖I m ω - I n ω‖₊ : ℝ≥0∞) ^ 2)
                = (fun ω => (‖I n ω - I m ω‖₊ : ℝ≥0∞) ^ 2) from funext (fun ω => by
              rw [show I m ω - I n ω = -(I n ω - I m ω) from by ring, nnnorm_neg]),
            add_comm (2 * Aφ m)]
          exact eulerStepIntegral_cauchy_le N ℱ hℱ hT φ h_meas hS hSfin hnm (Bi n) (Bi m) (ci n)
            (ci m)
            (hBim n) (hBim m) (hBiS n) (hBiS m) (hcib n) (hcib m) (hcim n) (hcim m)
            (hcia n) (hcia m)
      refine lt_of_le_of_lt hle ?_
      calc 2 * Aφ m + 2 * Aφ n = Aφ m * 2 + Aφ n * 2 := by ring
        _ < δ * 2 + δ * 2 :=
            ENNReal.add_lt_add
              (ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) (hN0 m hm))
              (ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) (hN0 n hn))
        _ = ε ^ (2 : ℝ) := by
            rw [show δ * 2 + δ * 2 = 4 * δ from by ring, hδ,
              ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    exact (ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq
  obtain ⟨F, hF_mem, hF_tend⟩ := exists_L2_limit_of_memLp_cauchySeq hImem hcauchy
  exact ⟨Ki, Bi, ci, F, hF_mem, hF_tend⟩
end LevyStochCalc.Poisson.Compensated

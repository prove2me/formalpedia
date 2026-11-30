-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.eulerStepIntegral_cauchy_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:30:36.839076+00:00
-- url     : https://prove2.me/submissions/9c60b5ce-a8bf-49f5-bbe9-453eb0addbf6

import Definitions.hex_da.hex_e1.Def_LevyStochCalc_Poisson_CompensatedDensityLimit_F001
import Theorems.hex_43.hex_f6.Thm_LevyStochCalc_Poisson_Compensated_lintegral_triple_add
import Theorems.hex_ef.hex_58.Thm_LevyStochCalc_Poisson_Compensated_triple_ofReal_integral_eq_lintegral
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
    {S : Set E} (hS : MeasurableSet S) (hSfin : ν S ≠ ⊤) {a b : ℕ} (hab : a ≤ b)
    {Kia : Fin (2 ^ a) → ℕ} {Kib : Fin (2 ^ b) → ℕ}
    (Bia : ∀ i, Fin (Kia i) → Set E) (Bib : ∀ i, Fin (Kib i) → Set E)
    (cia : ∀ i, Fin (Kia i) → Ω → ℝ) (cib : ∀ i, Fin (Kib i) → Ω → ℝ)
    (hBiam : ∀ i k, MeasurableSet (Bia i k)) (hBibm : ∀ i k, MeasurableSet (Bib i k))
    (hBiaS : ∀ i k, Bia i k ⊆ S) (hBibS : ∀ i k, Bib i k ⊆ S)
    (hciab : ∀ i k, ∃ M, ∀ ω, |cia i k ω| ≤ M) (hcibb : ∀ i k, ∃ M, ∀ ω, |cib i k ω| ≤ M)
    (hciam : ∀ i k, Measurable (cia i k)) (hcibm : ∀ i k, Measurable (cib i k))
    (hciaa : ∀ i k, @MeasureTheory.StronglyMeasurable Ω ℝ _
      (ℱ (dyadicPartition T a i.castSucc)) (cia i k))
    (hciba : ∀ i k, @MeasureTheory.StronglyMeasurable Ω ℝ _
      (ℱ (dyadicPartition T b i.castSucc)) (cib i k)) :
    ∫⁻ ω, (‖(∑ i : Fin (2 ^ a), ∑ k, cia i k ω
          * N.compensated (Set.Ioc (dyadicPartition T a i.castSucc)
              (dyadicPartition T a i.succ) ×ˢ Bia i k) ω)
        - ∑ i : Fin (2 ^ b), ∑ k, cib i k ω
          * N.compensated (Set.Ioc (dyadicPartition T b i.castSucc)
              (dyadicPartition T b i.succ) ×ˢ Bib i k) ω‖₊ : ℝ≥0∞) ^ 2 ∂P
      ≤ 2 * (∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e, (‖φ ω s e
            - ∑ i : Fin (2 ^ a), (Set.Ioc (dyadicPartition T a i.castSucc)
                (dyadicPartition T a i.succ)).indicator (fun _ => (1 : ℝ)) s
              * ∑ k, cia i k ω * (Bia i k).indicator (fun _ => (1 : ℝ)) e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume
                ∂P)
        + 2 * (∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e, (‖φ ω s e
            - ∑ i : Fin (2 ^ b), (Set.Ioc (dyadicPartition T b i.castSucc)
                (dyadicPartition T b i.succ)).indicator (fun _ => (1 : ℝ)) s
              * ∑ k, cib i k ω * (Bib i k).indicator (fun _ => (1 : ℝ)) e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume
                ∂P) := by
  have hBiaf : ∀ i k, ν (Bia i k) ≠ ⊤ := fun i k => ne_top_of_le_ne_top hSfin (measure_mono (hBiaS
    i k))
  have hBibf : ∀ i k, ν (Bib i k) ≠ ⊤ := fun i k => ne_top_of_le_ne_top hSfin (measure_mono (hBibS
    i k))
  set ea : Ω → ℝ → E → ℝ := fun ω s e => ∑ i : Fin (2 ^ a),
    (Set.Ioc (dyadicPartition T a i.castSucc) (dyadicPartition T a i.succ)).indicator
      (fun _ => (1 : ℝ)) s * ∑ k, cia i k ω * (Bia i k).indicator (fun _ => (1 : ℝ)) e with hea
  set eb : Ω → ℝ → E → ℝ := fun ω s e => ∑ i : Fin (2 ^ b),
    (Set.Ioc (dyadicPartition T b i.castSucc) (dyadicPartition T b i.succ)).indicator
      (fun _ => (1 : ℝ)) s * ∑ k, cib i k ω * (Bib i k).indicator (fun _ => (1 : ℝ)) e with heb
  obtain ⟨Ca, hCa⟩ := markEval_bounded (dyadicPartition T a) Bia cia hciab
  obtain ⟨Cb, hCb⟩ := markEval_bounded (dyadicPartition T b) Bib cib hcibb
  have hh_bdd : ∀ ω s e, |ea ω s e - eb ω s e| ≤ Ca + Cb := fun ω s e =>
    (abs_sub _ _).trans (add_le_add (hCa ω s e) (hCb ω s e))
  have hh_supp : ∀ ω s e, e ∉ S → ea ω s e - eb ω s e = 0 := fun ω s e he => by
    simp only [hea, heb]
    rw [markEval_supp (dyadicPartition T a) Bia cia hBiaS ω s e he,
      markEval_supp (dyadicPartition T b) Bib cib hBibS ω s e he, sub_zero]
  have hh_meas : Measurable (fun p : Ω × ℝ × E => ea p.1 p.2.1 p.2.2 - eb p.1 p.2.1 p.2.2) :=
    (markEval_measurable (dyadicPartition T a) Bia cia hBiam hciam).sub
      (markEval_measurable (dyadicPartition T b) Bib cib hBibm hcibm)
  have hmemdiff : MeasureTheory.MemLp (fun ω => (∑ i : Fin (2 ^ a), ∑ k, cia i k ω
        * N.compensated (Set.Ioc (dyadicPartition T a i.castSucc)
            (dyadicPartition T a i.succ) ×ˢ Bia i k) ω)
      - ∑ i : Fin (2 ^ b), ∑ k, cib i k ω
        * N.compensated (Set.Ioc (dyadicPartition T b i.castSucc)
            (dyadicPartition T b i.succ) ×ˢ Bib i k) ω) 2 P :=
    (eulerStepIntegral_memLp N (dyadicPartition T a) Bia cia hBiam hBiaf hciab hciam).sub
      (eulerStepIntegral_memLp N (dyadicPartition T b) Bib cib hBibm hBibf hcibb hcibm)
  rw [lintegral_sq_eq_ofReal_integral hmemdiff,
    stepIntegral_crossres_diff_isometry N ℱ hℱ hT hab Bia Bib cia cib hBiam hBibm hBiaf hBibf
      hciab hcibb hciam hcibm hciaa hciba,
    triple_ofReal_integral_eq_lintegral (fun ω s e => ea ω s e - eb ω s e) hh_meas hh_bdd hS hSfin
      hh_supp]
  have hswap : ∀ ω, (∫⁻ e, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖ea ω s e - eb ω s e‖₊ : ℝ≥0∞) ^ 2
        ∂volume ∂ν)
      = ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e, (‖ea ω s e - eb ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume := by
    intro ω
    rw [MeasureTheory.lintegral_lintegral_swap]
    exact ((ENNReal.continuous_coe.measurable.comp
      (((hh_meas.comp (by fun_prop : Measurable fun q : E × ℝ =>
        ((ω, q.2, q.1) : Ω × ℝ × E)))).nnnorm)).pow_const 2).aemeasurable
  simp_rw [hswap]
  calc ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e, (‖ea ω s e - eb ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
          (2 * (‖φ ω s e - ea ω s e‖₊ : ℝ≥0∞) ^ 2 + 2 * (‖φ ω s e - eb ω s e‖₊ : ℝ≥0∞) ^ 2)
          ∂ν ∂volume ∂P := by
        refine lintegral_mono (fun ω => lintegral_mono (fun s => lintegral_mono (fun e => ?_)))
        have h := sq_nnnorm_add_le_two_mul (ea ω s e - φ ω s e) (φ ω s e - eb ω s e)
        rw [show ea ω s e - φ ω s e + (φ ω s e - eb ω s e) = ea ω s e - eb ω s e from by ring,
          show (‖ea ω s e - φ ω s e‖₊ : ℝ≥0∞) = ‖φ ω s e - ea ω s e‖₊ from by
            rw [show φ ω s e - ea ω s e = -(ea ω s e - φ ω s e) from by ring, nnnorm_neg],
          mul_add] at h
        exact h
      _ = 2 * (∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
            (‖φ ω s e - ea ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P)
          + 2 * (∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
            (‖φ ω s e - eb ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P) := by
        rw [lintegral_triple_add
          ((ENNReal.continuous_coe.measurable.comp
            ((h_meas.sub (markEval_measurable (dyadicPartition T a) Bia cia hBiam
              hciam)).nnnorm)).pow_const 2 |>.const_mul 2),
          lintegral_triple_const_mul 2 (by norm_num) _, lintegral_triple_const_mul 2 (by norm_num)
            _]
end LevyStochCalc.Poisson.Compensated

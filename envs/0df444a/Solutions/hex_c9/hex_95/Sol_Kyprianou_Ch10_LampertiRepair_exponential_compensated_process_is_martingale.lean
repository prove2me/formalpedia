-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.exponential_compensated_process_is_martingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:18:35.82253+00:00
-- url     : https://prove2.me/submissions/2ff19706-95a8-4787-86a2-d42c5e94a604

import Theorems.hex_e4.hex_2e.Thm_Kyprianou_Ch10_LampertiRepair_exponential_history_multiplier_gives_compensated_integral
import Theorems.hex_b4.hex_ca.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_primitive_is_adapted
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℝ≥0 m) (L : ℝ≥0 → Ω → ℝ) (ψ : ℝ)
    (hNon : ∀ t w, 0 ≤ L t w)
    (hInt : ∀ t, Integrable (L t) P)
    (hAdapt : ∀ t, Measurable[F t] (L t))
    (hR : ∀ w t, ContinuousWithinAt (fun s => L s w) (Ici t) t)
    (hJ : Measurable (fun p : ℝ × Ω => L (Real.toNNReal p.1) p.2))
    (hStep : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
      (∫ w in A, L t w ∂P) = Real.exp (((t : ℝ)-(s : ℝ))*ψ) * ∫ w in A, L s w ∂P) :
    Martingale (fun (t : ℝ≥0) w => L t w -
      ψ * (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r) w)) F P := by
  let C (t : ℝ≥0) (w : Ω) := ∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r) w
  let M := fun (t : ℝ≥0) w => L t w - ψ * C t w
  have hcM (t : ℝ≥0) : StronglyMeasurable[F t] (C t) := Kyprianou.Ch10.LampertiRepair.right_continuous_primitive_is_adapted F L hAdapt hR t
  have hcI (t : ℝ≥0) : Integrable (C t) P := by
    have H := Kyprianou.Ch10.LampertiRepair.exponential_history_multiplier_gives_compensated_integral P F L ψ hNon hInt hJ hStep 0 t zero_le univ MeasurableSet.univ
    exact (by simpa only [Measure.restrict_univ,NNReal.coe_zero] using H.2.1)
  have hcPath (t : ℝ≥0) : ∀ᵐ w ∂P,
      IntegrableOn (fun r : ℝ => L (Real.toNNReal r) w) (Ioc (0 : ℝ) (t : ℝ)) := by
    have H := Kyprianou.Ch10.LampertiRepair.exponential_history_multiplier_gives_compensated_integral P F L ψ hNon hInt hJ hStep 0 t zero_le univ MeasurableSet.univ
    simpa only [Measure.restrict_univ,NNReal.coe_zero] using H.1
  have hMsm (t : ℝ≥0) : StronglyMeasurable[F t] (M t) :=
    (hAdapt t).stronglyMeasurable.sub ((hcM t).const_mul ψ)
  have hMI (t : ℝ≥0) : Integrable (M t) P := (hInt t).sub ((hcI t).const_mul ψ)
  refine ⟨hMsm,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hMI t)
    (fun _ _ _ => (hMI s).integrableOn) (fun A hA _ => ?_)
    (hMsm s).aestronglyMeasurable).symm
  let U (w : Ω) := ∫ r in Ioc (s : ℝ) (t : ℝ), L (Real.toNNReal r) w
  have H := Kyprianou.Ch10.LampertiRepair.exponential_history_multiplier_gives_compensated_integral P F L ψ hNon hInt hJ hStep s t hst A hA
  have hUs : Integrable U (P.restrict A) := H.2.1
  have hPath : C t =ᵐ[P.restrict A] fun w => C s w + U w := by
    filter_upwards [(hcPath s).filter_mono (ae_restrict_le (s := A)),H.1] with w hs hu
    have h0s : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
    have hst' : (s : ℝ) ≤ (t : ℝ) := hst
    have hs' := (intervalIntegrable_iff_integrableOn_Ioc_of_le h0s).2 hs
    have hu' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst').2 hu
    have E := (intervalIntegral.integral_add_adjacent_intervals hs' hu').symm
    rw [intervalIntegral.integral_of_le h0s,intervalIntegral.integral_of_le hst',
      intervalIntegral.integral_of_le (h0s.trans hst')] at E
    exact E
  have hSum :
      (∫ w in A, C t w ∂P) = (∫ w in A, C s w ∂P) + ∫ w in A, U w ∂P := by
    rw [integral_congr_ae hPath,integral_add (hcI s).integrableOn hUs]
  change ∫ w in A, L s w - ψ * C s w ∂P = ∫ w in A, L t w - ψ * C t w ∂P
  rw [integral_sub (hInt s).integrableOn ((hcI s).integrableOn.const_mul ψ),
    integral_sub (hInt t).integrableOn ((hcI t).integrableOn.const_mul ψ),
    integral_const_mul,integral_const_mul,hSum]
  have hG := H.2.2
  change ψ * (∫ w in A, U w ∂P) = (∫ w in A, L t w ∂P) - ∫ w in A, L s w ∂P at hG
  rw [mul_add,hG]
  ring

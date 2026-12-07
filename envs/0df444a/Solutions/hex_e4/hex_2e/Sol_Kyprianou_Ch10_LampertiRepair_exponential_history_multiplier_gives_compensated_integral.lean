-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.exponential_history_multiplier_gives_compensated_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:51:33.961801+00:00
-- url     : https://prove2.me/submissions/7afcfdea-6921-4e58-a745-7df62518b2cb

import Theorems.hex_f7.hex_4f.Thm_Kyprianou_Ch10_LampertiRepair_exponential_increment_is_its_integral
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℝ≥0 m) (L : ℝ≥0 → Ω → ℝ) (ψ : ℝ)
    (hNon : ∀ t w, 0 ≤ L t w)
    (hInt : ∀ t, Integrable (L t) P)
    (hJ : Measurable (fun p : ℝ × Ω => L (Real.toNNReal p.1) p.2))
    (hStep : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
      (∫ w in A, L t w ∂P) = Real.exp (((t : ℝ)-(s : ℝ))*ψ) * ∫ w in A, L s w ∂P)
    (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[F s] A) :
    let U (w : Ω) := ∫ r in Ioc (s : ℝ) (t : ℝ), L (Real.toNNReal r) w
    (∀ᵐ w ∂P.restrict A, IntegrableOn (fun r : ℝ => L (Real.toNNReal r) w)
      (Ioc (s : ℝ) (t : ℝ))) ∧ Integrable U (P.restrict A) ∧
      ψ * (∫ w in A, U w ∂P) = (∫ w in A, L t w ∂P) - ∫ w in A, L s w ∂P := by
  let R := P.restrict A
  let I := Ioc (s : ℝ) (t : ℝ)
  let ν := (volume : Measure ℝ).restrict I
  let K := fun p : ℝ × Ω => L (Real.toNNReal p.1) p.2
  let f (r : ℝ) := Real.exp ((r-(s : ℝ))*ψ) * ∫ w, L s w ∂R
  have hf : Continuous f := by unfold f; fun_prop
  have hfInt : Integrable f ν := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have huv (r : ℝ) (hr : r ∈ I) : (∫ w, K (r,w) ∂R) = f r := by
    have hr0 : 0 ≤ r := s.coe_nonneg.trans hr.1.le
    have hsr : s ≤ Real.toNNReal r := by
      change (s : ℝ) ≤ (Real.toNNReal r : ℝ)
      rw [Real.coe_toNNReal _ hr0]
      exact hr.1.le
    change (∫ w in A, L (Real.toNNReal r) w ∂P) = f r
    rw [hStep s _ hsr A hA,Real.coe_toNNReal _ hr0]
  have huv_ae : (fun r => ∫ w, K (r,w) ∂R) =ᵐ[ν] f :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => huv r hr)
  have hNorm : (fun r => ∫ w, ‖K (r,w)‖ ∂R) =ᵐ[ν] f := by
    refine huv_ae.mono fun r hr => ?_
    have he (w : Ω) : ‖K (r,w)‖ = K (r,w) := Real.norm_of_nonneg (hNon _ _)
    simpa only [he] using hr
  have hi : Integrable K (ν.prod R) :=
    (integrable_prod_iff hJ.aestronglyMeasurable).2
      ⟨Eventually.of_forall (fun r => (hInt (Real.toNNReal r)).integrableOn),
        hfInt.congr hNorm.symm⟩
  have hFub :
      (∫ w, (∫ r, K (r,w) ∂ν) ∂R) = ∫ r, f r ∂ν := by
    rw [← integral_prod_symm K hi,integral_prod K hi]
    exact integral_congr_ae huv_ae
  have hh : ∀ᵐ w ∂R, Integrable (fun r : ℝ => K (r,w)) ν :=
    ((integrable_prod_iff' hJ.aestronglyMeasurable).1 hi).1
  refine ⟨hh,hi.integral_prod_right,?_⟩
  change ψ * (∫ w, (∫ r, K (r,w) ∂ν) ∂R) = (∫ w in A, L t w ∂P) - ∫ w in A, L s w ∂P
  rw [hFub,hStep s t hst A hA]
  change ψ * (∫ r, Real.exp ((r-(s : ℝ))*ψ) * (∫ w, L s w ∂R) ∂ν) = _
  rw [integral_mul_const,← mul_assoc,Kyprianou.Ch10.LampertiRepair.exponential_increment_is_its_integral ψ (s : ℝ) (t : ℝ) (show (s : ℝ) ≤ (t : ℝ) from hst)]
  ring

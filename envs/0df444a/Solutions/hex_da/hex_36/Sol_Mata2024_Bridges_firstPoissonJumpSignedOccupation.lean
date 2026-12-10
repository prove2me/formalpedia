-- Prove2me | solution 1 for Mata2024.Bridges.firstPoissonJumpSignedOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:41:13.688365+00:00
-- url     : https://prove2.me/submissions/0927d48e-db17-43e0-8382-c5d8c2ca2d0a

import Theorems.hex_e9.hex_ed.Thm_Noba2021_Bridges_exponentialClockPreExitKernel
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q r C : ℝ) (hr : 0<r) (hq : 0≤q) (hC : 0≤C)
    (S : Ω → Set ℝ) (hS : ∀ ω, MeasurableSet (S ω))
    (H : Ω → ℝ → ℝ → ℝ) (hH : ∀ ω s z, ‖H ω s z‖≤C)
    (hm : Measurable (fun p : Ω × (ℝ × ℝ) =>
      (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1)) :
    (∫ p : Ω × (ℝ × ℝ),
      (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1
          ∂(P.prod ((expMeasure r).prod μ))) =
      r*(∫ ω, ∫ s in Ici (0:ℝ)∩S ω,
        Real.exp (-(q+r)*s)*(∫ z,H ω s z ∂μ) ∂(volume : Measure ℝ) ∂P) := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let f (ω : Ω) (s z : ℝ) := (S ω ∩ Ici 0).indicator (fun t => Real.exp (-q*t)*H ω t z) s
  have hb (ω : Ω) (s z : ℝ) : ‖f ω s z‖≤C := by
    by_cases h : s∈S ω∩Ici 0
    · have hEx : Real.exp (-q*s)≤1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) h.2)
      unfold f
      rw [indicator_of_mem h,norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hH _ _ _) (Real.exp_pos _).le).trans (mul_le_of_le_one_left hC hEx)
    · simpa only [f,indicator_of_notMem h,norm_zero] using hC
  have hI : Integrable (fun p : Ω × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (P.prod ((expMeasure r).prod μ)) := Integrable.of_bound hm.aestronglyMeasurable C
        (Eventually.of_forall (fun p => hb p.1 p.2.1 p.2.2))
  have hLocal (ω : Ω) : Integrable (fun p : ℝ × ℝ => f ω p.1 p.2) ((expMeasure r).prod μ) := by
    have hme : Measurable (fun p : ℝ × ℝ => f ω p.1 p.2) :=
      hm.comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hme.aestronglyMeasurable C
      (Eventually.of_forall (fun p => hb ω p.1 p.2))
  change (∫ p : Ω × (ℝ × ℝ), f p.1 p.2.1 p.2.2 ∂(P.prod ((expMeasure r).prod μ)))=_
  rw [integral_prod _ hI,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  change (∫ p : ℝ × ℝ, f ω p.1 p.2 ∂(expMeasure r).prod μ) = _
  rw [integral_prod _ (hLocal ω)]
  have he (s : ℝ) :
      (∫ z, f ω s z ∂μ)=(S ω∩Ici 0).indicator
        (fun t => Real.exp (-q*t)*(∫ z,H ω t z ∂μ)) s := by
    by_cases h : s∈S ω∩Ici 0
    · simp only [f,indicator_of_mem h,integral_const_mul]
    · simp [f,h]
  simp_rw [he]
  have HH := Noba2021.Bridges.exponentialClockPreExitKernel (fun s => ∫ z,H ω s z ∂μ)
    q r hr (S ω∩Ici 0) ((hS ω).inter measurableSet_Ici)
  have heS : Ici (0:ℝ)∩(S ω∩Ici 0)=Ici 0∩S ω := by ext s; simp [and_comm, and_left_comm]
  rwa [heS] at HH

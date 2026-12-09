-- Prove2me | solution 1 for Noba2021.Bridges.exponentialClockPreExitKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:21:32.522335+00:00
-- url     : https://prove2.me/submissions/f8d32e2f-af32-47cf-93bf-e935a103fb81

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (h : ℝ → ℝ) (q r : ℝ) (hr : 0 < r) (S : Set ℝ)
    (hS : MeasurableSet S) :
    (∫ t, S.indicator (fun t => Real.exp (-q*t)*h t) t ∂expMeasure r) =
      r*(∫ t in Ici 0 ∩ S, Real.exp (-(q+r)*t)*h t) := by
  let f (t : ℝ) := S.indicator (fun t => Real.exp (-q*t)*h t) t
  let k := exponentialPDF r
  have hm : Measurable k := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hfin : ∀ᵐ t : ℝ ∂volume, k t < ⊤ := Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  change (∫ t, f t ∂volume.withDensity k) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin f,← integral_const_mul,
    ← integral_indicator (measurableSet_Ici.inter hS)]
  apply integral_congr_ae
  refine Eventually.of_forall (fun t => ?_)
  change (k t).toReal • f t =
    (Ici (0:ℝ) ∩ S).indicator (fun u => r*(Real.exp (-(q+r)*u)*h u)) t
  by_cases ht : 0 ≤ t
  · have H : k t = ENNReal.ofReal (r*Real.exp (-(r*t))) := exponentialPDF_of_nonneg ht
    rw [H,ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le),smul_eq_mul]
    by_cases hmem : t ∈ S
    · have h' : t ∈ Ici (0:ℝ) ∩ S := ⟨ht,hmem⟩
      simp only [f,indicator_of_mem hmem,indicator_of_mem h']
      calc
        _ = r*(Real.exp (-(r*t))*Real.exp (-q*t))*h t := by ring
        _ = _ := by
          rw [← Real.exp_add,show -(r*t)+ -q*t=-(q+r)*t by ring]
          ring
    · have hn : t ∉ Ici (0:ℝ) ∩ S := fun hn => hmem hn.2
      simp [f,hmem,hn]
  · have H : k t = 0 := exponentialPDF_of_neg (lt_of_not_ge ht)
    have hn : t ∉ Ici (0:ℝ) ∩ S := fun hn => ht hn.1
    simp only [H,ENNReal.toReal_zero,zero_smul,indicator_of_notMem hn]

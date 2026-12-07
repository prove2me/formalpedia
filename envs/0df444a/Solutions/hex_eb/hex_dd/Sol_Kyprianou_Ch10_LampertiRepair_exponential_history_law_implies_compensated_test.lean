-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.exponential_history_law_implies_compensated_test
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:49:55.333464+00:00
-- url     : https://prove2.me/submissions/ebe443b7-534a-4151-b8b6-2125cef0058b

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (H : ℝ × Ω → ℝ) (A : Set Ω) (a b ψ : ℝ) (hab : a ≤ b)
    (hJ : Integrable H ((volume.restrict (Ioc a b)).prod (P.restrict A)))
    (hb : Integrable (fun w => H (b,w)) (P.restrict A))
    (hE : ∀ t ∈ Icc a b, (∫ w in A, H (t,w) ∂P) =
      Real.exp (ψ * (t-a)) * ∫ w in A, H (a,w) ∂P) :
    (∫ w in A, H (b,w) - ψ * (∫ t in a..b, H (t,w)) ∂P) =
      ∫ w in A, H (a,w) ∂P := by
  let I := volume.restrict (Ioc a b)
  let Q := P.restrict A
  let c := ∫ w, H (a,w) ∂Q
  let g (t : ℝ) := Real.exp (ψ * (t-a)) * c
  letI : IsFiniteMeasure I := ⟨by
    simpa [I] using (measure_Ioc_lt_top (μ := volume) (a := a) (b := b))⟩
  have hI : Integrable (fun w => ∫ t in a..b, H (t,w)) Q := by
    simpa only [intervalIntegral.integral_of_le hab] using
      hJ.integral_prod_right (μ := I) (ν := Q)
  have ex :
      (∫ w in A, (∫ t in a..b, H (t,w)) ∂P) = ∫ t in a..b, g t := by
    calc
      _ = ∫ t in a..b, ∫ w in A, H (t,w) ∂P := by
        simp only [intervalIntegral.integral_of_le hab]
        exact (integral_integral_swap (μ := I) (ν := Q) (f := fun t w => H (t,w)) hJ).symm
      _ = _ := intervalIntegral.integral_congr (fun t ht => hE t (by simpa only [uIcc_of_le hab] using ht))
  have dg (t : ℝ) : HasDerivAt g (ψ * g t) t := by
    dsimp [g]
    have he := (((hasDerivAt_id t).sub_const a).const_mul ψ).exp.mul_const c
    simp only [id_eq,mul_one] at he
    convert he using 1 <;> try ring
    all_goals first | rfl | ring
  have hG : Continuous g := by dsimp [g]; fun_prop
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dg t)
    ((continuous_const.mul hG).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hd
  rw [integral_sub hb (hI.const_mul ψ),integral_const_mul,ex,hE b ⟨hab,le_rfl⟩,hd]
  simp [g,c,Q]

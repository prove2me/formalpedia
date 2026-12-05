-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.mellin_mixed_transition_from_event_mgf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:53:30.519153+00:00
-- url     : https://prove2.me/submissions/364f8015-882f-4b01-8979-2905b7615a93

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Theorems.hex_62.hex_cd.Thm_Kyprianou_Ch08_StageB_mellin_positive_dilation

open MeasureTheory Set Function Filter
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (W Z : Ω → ℝ) (A : ℝ → ℝ) (c ν : ℝ) (hc : 0 < c)
    (hW : Integrable (fun p : Ω × ℝ => Real.exp (p.2*W p.1-A p.2)*p.2^(ν-1))
      (P.prod (volume.restrict (Ioi (0 : ℝ)))))
    (hZ : Integrable (fun p : Ω × ℝ => Real.exp (p.2*Z p.1-A p.2)*p.2^(ν-1))
      (P.prod (volume.restrict (Ioi (0 : ℝ)))))
    (hMGF : ∀ v : ℝ, 0 < v →
      (∫ w, Real.exp (v*Z w) ∂P) =
        Real.exp (A v-A (c*v)) * (∫ w, Real.exp ((c*v)*W w) ∂P)) :
    (∫ w, (∫ v in Ioi (0 : ℝ), Real.exp (v*Z w-A v)*v^(ν-1) ∂volume) ∂P) =
      c^(-ν) * (∫ w, (∫ u in Ioi (0 : ℝ), Real.exp (u*W w-A u)*u^(ν-1) ∂volume) ∂P) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let K (X : Ω → ℝ) (w : Ω) (v : ℝ) := Real.exp (v*X w-A v) * v^(ν-1)
  let G (v : ℝ) := ∫ w, Real.exp (v*W w-A v) ∂P
  have hKw (v : ℝ) : (∫ w, K W w v ∂P) = G v*v^(ν-1) :=
    integral_mul_const _ _
  have hInt : IntegrableOn (fun u : ℝ => G u*u^(ν-1)) (Ioi 0) := by
    apply hW.integral_prod_right.congr
    exact ae_of_all μ hKw
  have hKfac (X : Ω → ℝ) (w : Ω) (v : ℝ) :
      K X w v = (Real.exp (-A v)*v^(ν-1))*Real.exp (v*X w) := by
    dsimp [K]
    rw [show v*X w-A v = -A v+v*X w by ring, Real.exp_add]
    ring
  have hMG (v : ℝ) (hv : 0 < v) : (∫ w, K Z w v ∂P) = G (c*v)*v^(ν-1) := by
    simp_rw [hKfac]
    rw [integral_const_mul, hMGF v hv]
    have hg : G (c*v) = Real.exp (-A (c*v)) * ∫ w, Real.exp ((c*v)*W w) ∂P := by
      dsimp [G]
      simp_rw [show ∀ w : Ω, (c*v)*W w-A (c*v) = -A (c*v)+(c*v)*W w by intro w; ring,
        Real.exp_add, integral_const_mul]
    rw [hg]
    calc
      _ = (Real.exp (-A v)*Real.exp (A v-A (c*v))) *
          (∫ w, Real.exp ((c*v)*W w) ∂P) * v^(ν-1) := by ring
      _ = _ := by rw [← Real.exp_add, show -A v+(A v-A (c*v)) = -A (c*v) by ring]
  have hScale := (Kyprianou.Ch08.StageB.mellin_positive_dilation G c ν hc hInt).2
  calc
    (∫ w, ∫ v, K Z w v ∂μ ∂P) = ∫ v, ∫ w, K Z w v ∂P ∂μ := integral_integral_swap hZ
    _ = ∫ v, G (c*v)*v^(ν-1) ∂μ := integral_congr_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hMG))
    _ = c^(-ν) * ∫ v, G v*v^(ν-1) ∂μ := hScale
    _ = c^(-ν) * (∫ v, ∫ w, K W w v ∂P ∂μ) := by simp_rw [hKw]
    _ = c^(-ν) * (∫ w, ∫ v, K W w v ∂μ ∂P) :=
      congrArg (fun z => c^(-ν)*z) (integral_integral_swap (f := K W) hW).symm

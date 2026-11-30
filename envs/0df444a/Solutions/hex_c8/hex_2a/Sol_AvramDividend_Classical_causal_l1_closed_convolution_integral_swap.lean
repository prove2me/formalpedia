-- Prove2me | solution 1 for AvramDividend.Classical.causal_l1_closed_convolution_integral_swap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-22T21:58:15.211402+00:00
-- url     : https://prove2.me/submissions/d4cd924a-43fe-42ec-b59a-a61e353d1576

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_d5.hex_83.Thm_AvramDividend_Classical_causal_l1_closed_convolution_prod_integrable

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    (K g : ℝ → ℝ)
    (hK : IntegrableOn K (Ioi (0 : ℝ)) volume)
    (hg : ContinuousOn g (Ici (0 : ℝ)))
    (x : ℝ) (hx : 0 < x) :
    (∫ t in Ioc (0 : ℝ) x,
      (∫ (u : ℝ), ((Ioi (0 : ℝ)).indicator K) u *
        ((Icc (0 : ℝ) x).indicator g) (t - u) ∂volume) ∂volume) =
    (∫ (u : ℝ),
      (∫ t in Ioc (0 : ℝ) x,
        ((Ioi (0 : ℝ)).indicator K) u *
        ((Icc (0 : ℝ) x).indicator g) (t - u) ∂volume) ∂volume) := by
  have hJoint := causal_l1_closed_convolution_prod_integrable K g hK hg x hx
  have hRestricted : Integrable (fun p : ℝ × ℝ =>
      ((Ioi (0 : ℝ)).indicator K) p.2 *
      ((Icc (0 : ℝ) x).indicator g) (p.1 - p.2))
      ((volume.restrict (Ioc (0 : ℝ) x)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hJoint.integrableOn
  exact integral_integral_swap hRestricted

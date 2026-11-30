-- Prove2me | solution 1 for Kyprianou.Ch05.jumpMinIntegralTendstoZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:28:33.73729+00:00
-- url     : https://prove2.me/submissions/a704c32c-f466-4cb0-86d4-5ac894cf0f49

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    (Pi : Measure ℝ)
    (hPi : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min (1 : ℝ) z) ∂Pi) < ⊤) :
    Tendsto (fun x : ℝ => ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min x z) ∂Pi)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0)  := by
  have h : Tendsto (fun x : ℝ => ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min x z) ∂Pi)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (∫⁻ z in Ioi (0 : ℝ), (0 : ENNReal) ∂Pi)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence
      (fun z => ENNReal.ofReal (min (1 : ℝ) z))
    · exact Eventually.of_forall fun x => by fun_prop
    · have hsmall : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [hsmall] with x hx
      exact Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (min_le_min hx.le le_rfl)
    · exact ne_of_lt hPi
    · filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with z hz
      have he : Tendsto (fun x : ℝ => ENNReal.ofReal (min x z))
          (nhds 0) (nhds (ENNReal.ofReal (min 0 z))) :=
        ((ENNReal.continuous_ofReal.comp (continuous_id.min continuous_const)).continuousAt)
      rw [min_eq_left hz.le,ENNReal.ofReal_zero] at he
      exact he.mono_left nhdsWithin_le_nhds
  simpa using h

-- Prove2me | solution 1 for SeveralComplexVariables.hasFPowerSeriesOnBall_polydiscCauchy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:40.112394+00:00
-- url     : https://prove2.me/submissions/293e1692-686e-462c-9137-0c9722adb662

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Theorems.hex_c0.hex_e9.Thm_SeveralComplexVariables_hasFPowerSeriesOnBall_polydiscCauchy_full

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {d : ℕ}
    {f : (Fin d → ℂ) → E} {c : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closedPolydisc c R))
    (hfa : ∀ z ∈ closedPolydisc c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i))
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) :
    HasFPowerSeriesOnBall f (polydiscCauchySeries f c R) c
      (ENNReal.ofReal (R / 2)) := by
  exact (hasFPowerSeriesOnBall_polydiscCauchy_full hR hfc hfa hM).mono
    (ENNReal.ofReal_pos.mpr (by positivity))
    (ENNReal.ofReal_le_ofReal (by linarith))
end SeveralComplexVariables

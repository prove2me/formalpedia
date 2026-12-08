-- Prove2me | Theorems.hex_03.hex_dc.Thm_Noba2018_Periodic_positive_drift_classical
-- name    : Noba2018.Periodic.positive_drift_classical
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:51:55.182693+00:00
-- url     : https://prove2.me/theorems/03dca7a9-c4c5-5f75-8178-1f795a3f2e0a
-- title:
--   Positive deterministic drift: scale and classical benchmark
-- statement:
--   Let the risk process have compensated drift $c>0$, Gaussian coefficient zero and zero Lévy measure, with a right-continuous filtration containing all null sets at time zero. For $q>0$ and a $q$-scale function $W$, almost surely the path is $X_t=ct$ at every nonnegative time. The scale is zero on negative reserves and $e^{qx/c}/c$ on nonnegative reserves. The classical barrier is zero and the classical dividend value at each $x\geq0$ is $x+c/q$.
-- source:
--   Noba et al. (2018), Sections 2–3 and Remark 3.2; explicit deterministic positive-drift extension of the initial model wording, derived here.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem positive_drift_classical {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hc : 0 < L.c) (hσ : L.σ = 0) (hν : L.ν = 0)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hF : 𝓕.IsRightContinuous)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, L.X t ω = L.c * (t : ℝ)) ∧
    (∀ x : ℝ, W x = if x < 0 then 0 else Real.exp (q*x/L.c)/L.c) ∧
    cstar W = 0 ∧
    (∀ x ≥ 0, valueFunction L q x = ENNReal.ofReal (x + L.c/q)) := by
  sorry

end Noba2018.Periodic

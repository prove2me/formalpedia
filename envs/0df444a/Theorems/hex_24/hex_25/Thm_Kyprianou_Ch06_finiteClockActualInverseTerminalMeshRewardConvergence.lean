-- Prove2me | Theorems.hex_24.hex_25.Thm_Kyprianou_Ch06_finiteClockActualInverseTerminalMeshRewardConvergence
-- name    : Kyprianou.Ch06.finiteClockActualInverseTerminalMeshRewardConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:09:04.153204+00:00
-- url     : https://prove2.me/theorems/24255bf8-fe8f-5d6a-ac36-1079de475529
-- title:
--   Terminal height reward is the limit of finite-lifetime inverse mesh rewards
-- statement:
--   For a finite admissible maximum clock with exponential inverse survival and height marginals, the terminal chronological maximum transform equals the limit of the inverse mesh reward differences. The mixed integrability assumption permits the subtraction of the integrals; the conclusion is a pathwise mesh approximation and dominated convergence statement.
-- source:
--   Kyprianou (2006), Exercises 6.5 and 6.7; geometric killing on the ladder local-time mesh.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteClockActualInverseTerminalMeshRewardConvergence
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (beta k0 kb m : ℝ) (hb : 0 ≤ beta)
    (hFinite : ∀ᵐ w ∂P, ∃ a : NNReal, ∀ t : NNReal, L t w ≤ a)
    (hK0 : ∀ s : NNReal,
      (∫ w, if inverseLocalTime L s w = ⊤ then (0:ℝ) else 1 ∂P) =
        Real.exp (-(s:ℝ)*k0))
    (hKB : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℝ) else Real.exp (-beta*runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(s:ℝ)*kb))
    (hMixed : ∀ h : ℝ, 0 < h → ∀ n : ℕ,
      Integrable (fun w =>
        let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:ℝ) else
          Real.exp (-beta*runningMaximum X (tau.untopD 0) w)) P)
    (hChrono : Tendsto (fun t : NNReal =>
      ∫ w, Real.exp (-beta*runningMaximum X t w) ∂P) atTop (nhds m)) :
    Tendsto (fun h : ℝ => ∑' n : ℕ, (
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        if tau = ⊤ then (0:ℝ) else Real.exp (-beta*runningMaximum X (tau.untopD 0) w) ∂P) -
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:ℝ) else Real.exp (-beta*runningMaximum X (tau.untopD 0) w) ∂P)))
      (nhdsWithin 0 (Ioi 0))
      (nhds m) := by
  sorry
end Kyprianou.Ch06

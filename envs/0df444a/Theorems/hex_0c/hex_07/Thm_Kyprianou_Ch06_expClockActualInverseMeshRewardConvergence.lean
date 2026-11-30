-- Prove2me | Theorems.hex_0c.hex_07.Thm_Kyprianou_Ch06_expClockActualInverseMeshRewardConvergence
-- name    : Kyprianou.Ch06.expClockActualInverseMeshRewardConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:35:59.970218+00:00
-- url     : https://prove2.me/theorems/0c07a8fa-3cd5-4e88-8367-b4ba2219b2d8
-- title:
--   Chronological exponential-clock reward is the limit of actual ladder mesh rewards
-- statement:
--   The sum over inverse local-time mesh cells of current-height reward times the probability of the independent chronological clock falling in the cell converges to the exponential-clock supremum Laplace transform. Only the pathwise mesh approximation and dominated convergence are required, rather than a ladder factorisation theorem.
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
theorem expClockActualInverseMeshRewardConvergence
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (p beta k0 kb : ℝ) (hp : 0 < p) (hb : 0 ≤ beta)
    (hK0 : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ)) ∂P) =
        Real.exp (-(s:ℝ)*k0))
    (hKB : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ) -
          beta*runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(s:ℝ)*kb))
    (e : Omega → NNReal) (he : Measurable e)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t:ℝ))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    Tendsto (fun h : ℝ => ∑' n : ℕ, (
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ) -
          beta*runningMaximum X (tau.untopD 0) w) ∂P) -
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:ℝ) else Real.exp (-p*((tauNext.untopD 0:NNReal):ℝ) -
          beta*runningMaximum X (tau.untopD 0) w) ∂P)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ w, Real.exp (-beta*runningMaximum X (e w) w) ∂P)) := by
  sorry
end Kyprianou.Ch06

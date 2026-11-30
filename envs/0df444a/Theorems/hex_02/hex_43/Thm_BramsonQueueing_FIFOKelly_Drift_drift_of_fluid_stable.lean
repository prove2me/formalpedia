-- Prove2me | Theorems.hex_02.hex_43.Thm_BramsonQueueing_FIFOKelly_Drift_drift_of_fluid_stable
-- name    : BramsonQueueing.FIFOKelly.Drift.drift_of_fluid_stable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:47:18.295381+00:00
-- url     : https://prove2.me/theorems/0243e246-6b66-502d-981b-6300fa41f9fe
-- title:
--   Stable associated fluid model gives the multiplicative Foster drift
-- statement:
--   Consider an HL queueing network whose sample paths satisfy the pathwise queueing network equations and the FIFO equation on the good set, such that the FIFO fluid model is associated with the network and is stable (there is $N$ with $Z(t)=0$ for $t\ge N|Z(0)|$ for every fluid solution). Then the multiplicative Foster drift (4.28) holds: there are $c>0$, $\varepsilon\in(0,1)$ and $\kappa_0>0$ such that, with $m(x)=\max(|x|,\kappa_0)$,
--   $$\mathbb E_x|X(t)|\le(1-\varepsilon)\,m(x)\qquad\text{whenever } c\,m(x)\le t\le 2c\,m(x).$$
--
--   This is the analytic core of the proof of Theorem 4.16 (Steps 1 and 2, giving (4.99)–(4.100)).
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950 (2008), proof of Theorem 4.16, (4.98)-(4.111), printed pp. 122-124 (PDF 130-132)

import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

namespace BramsonQueueing.FIFOKelly

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

theorem Drift.drift_of_fluid_stable {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω)
    (hF : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S,
      FIFO N.parameters (networkPaths N x ω))
    (hA : Associated N (fifoModel N.parameters))
    (hS : FluidStable (fifoModel N.parameters).Solution) :
    ∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ (x : S) (t : ℝ≥0),
      c * max (nsize N x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (nsize N x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x) ≤
        ENNReal.ofReal ((1 - ε) * max (nsize N x) κ₀) := by sorry

end BramsonQueueing.FIFOKelly

-- Prove2me | Theorems.hex_38.hex_33.Thm_Kyprianou_Ch10_LampertiRepair_actual_one_start_raw_coupling_from_normalized_splice
-- name    : Kyprianou.Ch10.LampertiRepair.actual_one_start_raw_coupling_from_normalized_splice
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:26:12.836304+00:00
-- url     : https://prove2.me/theorems/383360e1-30b2-55a6-9cc3-08f29ef3a10a
-- title:
--   The original normalized population splice yields an exact raw coupling at any positive start
-- statement:
--   Its true reverse clock and terminal marks determine both seam tests. An independent raw continuation restores the driver without detaching the original population path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Separation.Hausdorff
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Kyprianou.Ch10.LampertiRepair.actual_one_start_raw_coupling_from_normalized_splice {Ω ξ η : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [Nonempty ξ] [MeasurableSpace η]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (hExp : HasKilledLaplaceExponent X ζ T) (hI : IndependentKilling X ζ)
    (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (D : Levy.PositiveJumpPaths η) (hD : Levy.HasLevyLaw D)
    (E : Measure Mass) [IsProbabilityMeasure E] (hKill : Killing.HasExponentialKilling E id T.killing)
    (hRaw : ∀ d q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * D.path d w))) ∂D.law 0) =
        ENNReal.ofReal (Real.exp ((d : ℝ) * (Mechanism.psi T q + (T.killing : ℝ)))))
    (x : Time) (hx : 0 < x)
    (hReg : (¬ ∀ᵐ w ∂D.law (x : ℝ), Monotone (fun t => D.path t w)) →
      ∀ᵐ z ∂X.law 0, Levy.firstStrictNegative X.path z = 0)
    (hPast : ∀ a : Time, IndepFun (fun w t => D.path (min t a) w)
      (fun w t => D.path (a+t) w - D.path a w) (D.law (x : ℝ)))
    (hFuture : ∀ a : Time, (D.law (x : ℝ)).map (fun w t => D.path (a+t) w - D.path a w) =
      (D.law 0).map (fun w t => D.path t w)) :
    let Q := ((Y.law x).prod (X.law 0)).prod (D.law 0)
    ∃ (R : Time → ((Ω × ξ) × η) → ℝ) (κ : (Ω × ξ) × η → Mass),
      (∀ t, Measurable (R t)) ∧ Measurable κ ∧
      Q.map (fun p => (κ p,fun t => R t p)) = E.prod ((D.law (x : ℝ)).map (fun w t => D.path t w)) ∧
      (∀ᵐ p ∂Q, (∀ t, ContinuousWithinAt (fun s => R s p) (Ici t) t) ∧
        ∀ t : Time, 0 < t → ∃ l : ℝ, Tendsto (fun s => R s p) (𝓝[<] t) (𝓝 l) ∧ l ≤ R t p) ∧
      ∀ᵐ p ∂Q, ∀ t : Time,
        Killing.atLifetime R (Killing.firstLifetime (Levy.firstStrictNegative R) κ) t p =
          lampertiReverse Y p.1.1 t := by
  sorry

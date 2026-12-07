-- Prove2me | Theorems.hex_1e.hex_ea.Thm_Kyprianou_Ch10_LampertiRepair_same_rational_path_law_couples_right_continuous_paths
-- name    : Kyprianou.Ch10.LampertiRepair.same_rational_path_law_couples_right_continuous_paths
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:27:57.622912+00:00
-- url     : https://prove2.me/theorems/1eea68ed-5c62-581d-9af5-dacce5aa0597
-- title:
--   Equal rational laws couple entire population paths without changing the original probability measure
-- statement:
--   Couple the countable observations using a standard Borel driver; lift both right-continuity events outside null sets and use density.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.same_rational_path_law_couples_right_continuous_paths
    {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D]
    [Nonempty D] (P : Measure Ω) (R : Measure D)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (Y : ℝ≥0 → Ω → ℝ≥0∞) (V : ℝ≥0 → D → ℝ≥0∞)
    (hYm : ∀ t, Measurable (Y t)) (hVm : ∀ t, Measurable (V t))
    (hY : ∀ᵐ w ∂P, ∀ t, Tendsto (fun u => Y u w) (𝓝[Set.Ici t] t) (𝓝 (Y t w)))
    (hV : ∀ᵐ w ∂R, ∀ t, Tendsto (fun u => V u w) (𝓝[Set.Ici t] t) (𝓝 (V t w)))
    (hSame : P.map (fun w (q : ℚ) => Y (Real.toNNReal (q : ℝ)) w) =
      R.map (fun w (q : ℚ) => V (Real.toNNReal (q : ℝ)) w)) :
    ∃ Q : Measure (Ω × D), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧
      Q.map Prod.snd = R ∧ ∀ᵐ w ∂Q, ∀ t, Y t w.1 = V t w.2 := by sorry

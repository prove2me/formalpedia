-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.no_fixed_jump_for_genuine_driver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:52:02.45615+00:00
-- url     : https://prove2.me/submissions/0e5bbfe0-52ed-433e-a225-d0f35275cf54

import Theorems.hex_9d.hex_12.Thm_Kyprianou_Ch10_LampertiRepair_no_fixed_jump_from_stationary_increments
import Theorems.hex_b8.hex_f7.Thm_Kyprianou_Ch10_LampertiRepair_killing_left_trace_sampling_grid
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D : Type} [MeasurableSpace D] (X : Levy.PositiveJumpPaths D)
    (hX : Levy.HasLevyLaw X) (x : ℝ) (a : Time) (ha : 0 < a) :
    ∀ᵐ w ∂X.law x, Tendsto (fun t => X.path t w) (𝓝[<] a) (𝓝 (X.path a w)) := by
  letI := X.probability x
  letI := X.probability 0
  let k (n : ℕ) (s : Time) : ℕ := ⌊(s : ℝ) * ((n : ℝ) + 1)⌋₊ - 1
  let d (n j : ℕ) : Time := (j : Time) / ((n : Time) + 1)
  let grid (n : ℕ) := d n (k n a)
  have H := Kyprianou.Ch10.LampertiRepair.killing_left_trace_sampling_grid.2 a ha
  have hs (r t : Time) (hrt : r ≤ t) :
      (X.law x).map (fun w => X.path t w - X.path r w) = (X.law 0).map (X.path (t-r)) := by
    simpa only [add_tsub_cancel_of_le hrt] using hX.2.1 x r (t-r)
  have h0 : ∀ᵐ w ∂X.law 0, X.path 0 w = 0 :=
    (mem_ae_iff_prob_eq_one (X.coordinate_measurable 0 (measurableSet_singleton 0))).mpr (X.initial 0)
  have h := Kyprianou.Ch10.LampertiRepair.no_fixed_jump_from_stationary_increments (X.law x) (X.law 0) X.path
    X.coordinate_measurable hs h0 (fun w => hX.1 w 0) a (X.leftLimit a) grid H.2
    (fun n => (H.1 n).le) (Eventually.of_forall fun w => X.left_limit_correct w a ha)
  exact h.mono (fun w hw => hw ▸ X.left_limit_correct w a ha)

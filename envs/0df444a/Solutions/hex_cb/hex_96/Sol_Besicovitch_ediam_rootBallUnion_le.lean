-- Prove2me | solution 1 for Besicovitch.ediam_rootBallUnion_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:24:00.580147+00:00
-- url     : https://prove2.me/submissions/4acb2399-91ae-40ee-8ca9-5c31f35870a2

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_cc.hex_1e.Def_Besicovitch_BPC_RootBalls

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution (x y : X) (r : ℝ) :
    Metric.ediam (rootBallUnion x y r) ≤ ENNReal.ofReal (dist x y + 2 * r) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro a ha b hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hab : dist a b < 2 * r := by
      calc
        dist a b ≤ dist a x + dist x b := dist_triangle _ _ _
        _ < r + r := add_lt_add (Metric.mem_ball.mp ha) (Metric.mem_ball'.mp hb)
        _ = 2 * r := by ring
    exact hab.le.trans (le_add_of_nonneg_left dist_nonneg)
  · have hab : dist a b < dist x y + 2 * r := by
      calc
        dist a b ≤ dist a x + dist x y + dist y b := dist_triangle4 _ _ _ _
        _ < r + dist x y + r := by
          gcongr
          · exact Metric.mem_ball.mp ha
          · exact Metric.mem_ball'.mp hb
        _ = dist x y + 2 * r := by ring
    exact hab.le
  · have hab : dist a b < dist x y + 2 * r := by
      rw [dist_comm]
      calc
        dist b a ≤ dist b x + dist x y + dist y a := dist_triangle4 _ _ _ _
        _ < r + dist x y + r := by
          gcongr
          · exact Metric.mem_ball.mp hb
          · exact Metric.mem_ball'.mp ha
        _ = dist x y + 2 * r := by ring
    exact hab.le
  · have hab : dist a b < 2 * r := by
      calc
        dist a b ≤ dist a y + dist y b := dist_triangle _ _ _
        _ < r + r := add_lt_add (Metric.mem_ball.mp ha) (Metric.mem_ball'.mp hb)
        _ = 2 * r := by ring
    exact hab.le.trans (le_add_of_nonneg_left dist_nonneg)
end Besicovitch

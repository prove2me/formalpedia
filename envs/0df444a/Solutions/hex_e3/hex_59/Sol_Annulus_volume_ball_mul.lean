-- Prove2me | solution 1 for Annulus.volume_ball_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:57.184648+00:00
-- url     : https://prove2.me/submissions/796c0501-7dcf-4956-b00c-4a32818ea150

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (z : Plane) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    volume (ball z (r * s)) = ENNReal.ofReal (r ^ 2) * volume (ball z s) := by
  rw [Measure.addHaar_ball_mul_of_pos volume z hr, Measure.addHaar_ball_center volume z s,
    finrank_euclideanSpace_fin]
end Annulus

-- Prove2me | solution 1 for Annulus.Plank.cos_ang
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:23.849735+00:00
-- url     : https://prove2.me/submissions/70701fd7-5fbc-473f-b484-24f230a7ec93

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Theorems.hex_49.hex_bd.Thm_Annulus_Plank_abs_inner_n_le

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P Q : Plank) : Real.cos (P.ang Q) = |inner ℝ P.n Q.n| := by
  rw [ang, Real.cos_arccos (by linarith [abs_nonneg (inner ℝ P.n Q.n)]) (P.abs_inner_n_le Q)]
end Annulus.Plank

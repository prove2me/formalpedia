-- Prove2me | solution 1 for Annulus.Plank.inner_sq_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:25.072168+00:00
-- url     : https://prove2.me/submissions/9d7f5b1f-7112-4812-862c-6f191a4d6ed9

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_f2.hex_70.Thm_Annulus_inner_sq_add_inner_J_sq


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P Q : Plank) : inner ℝ P.n Q.n ^ 2 + inner ℝ (J P.n) Q.n ^ 2 = 1 := by
  have h := inner_sq_add_inner_J_sq P.n Q.n
  rwa [P.norm_n, Q.norm_n, one_pow, one_mul] at h
end Annulus.Plank

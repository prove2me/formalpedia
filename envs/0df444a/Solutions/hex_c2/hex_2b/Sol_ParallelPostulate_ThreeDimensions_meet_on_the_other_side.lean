-- Prove2me | solution 1 for ParallelPostulate.ThreeDimensions.meet_on_the_other_side
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T18:12:13.935821+00:00
-- url     : https://prove2.me/submissions/5d8c9355-032c-4db9-be44-3d9ee6332b84

module
public import Definitions.hex_dd.hex_95.Def_LeanPool_ParallelPostulate_Geometry
public import Definitions.hex_31.hex_70.Def_LeanPool_ParallelPostulate_Hilbert
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Definitions.hex_81.hex_8e.Def_LeanPool_ParallelPostulate
public import Theorems.hex_3f.hex_18.Thm_ParallelPostulate_HyperbolicPlane_Between_ne
public import Theorems.hex_e3.hex_c5.Thm_ParallelPostulate_Pairs_Figure_meet_eq
public import Theorems.hex_67.hex_90.Thm_ParallelPostulate_Pairs_Figure_side_b_one
public import Theorems.hex_26.hex_6a.Thm_ParallelPostulate_Pairs_Figure_side_b_pt
public import Theorems.hex_ed.hex_b2.Thm_ParallelPostulate_Pairs_Figure_side_c_one


set_option autoImplicit true
@[expose] public section
public section
open ParallelPostulate
open ParallelPostulate.ThreeDimensions
open Pairs
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace ParallelPostulate.ThreeDimensions
theorem _root_.solution (F : Figure K)
    (hb : 0 < F.a.side F.b.one) (hc : 0 < F.a.side F.c.one)
    (hsum : cross F.b.dir F.c.dir < 0) :
    ∃ t u : K, t < 0 ∧ u < 0 ∧ F.b.pt t = F.c.pt u ∧ F.a.side (F.b.pt t) < 0 := by
  rw [F.side_b_one] at hb
  rw [F.side_c_one] at hc
  have ht : cross F.a.dir F.c.dir / cross F.b.dir F.c.dir < 0 := div_neg_of_pos_of_neg hc hsum
  refine ⟨_, _, ht, div_neg_of_pos_of_neg hb hsum, F.meet_eq hsum.ne, ?_⟩
  rw [F.side_b_pt]
  exact mul_neg_of_neg_of_pos ht hb
end ParallelPostulate.ThreeDimensions

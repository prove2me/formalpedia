-- Prove2me | solution 1 for Auto.thetaTOffcenter_bracket_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:37:22.072084+00:00
-- url     : https://prove2.me/submissions/d8d2f9d5-f09b-4f5f-b928-963622c1c184

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) : bracketBump x ≤ 1 := by
  rw [bracketBump]
  exact (inv_le_one₀ (by positivity)).2 (by linarith [abs_nonneg x])
end Auto

-- Prove2me | solution 1 for SumDifferenceResults.pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:45:10.015365+00:00
-- url     : https://prove2.me/submissions/3e0a921b-201f-4fb4-956f-bc1c64d5087a

module
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Definitions.hex_58.hex_1b.Def_SumDifference_Solution
public import Theorems.hex_74.hex_aa.Thm_SumsDifferences_pair_ceiling_entropic


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumDifferenceResults
namespace SumDifferenceResults
theorem _root_.solution {G : Type*} [AddCommGroup G] [DecidableEq G] (X Y : Finset G) :
    (#(X - Y) : ℝ) ≤
      (#(X + Y) : ℝ) ^ ((9451 * Real.exp 1 - 3286) / (5378 * Real.exp 1 + 787)) := by
  exact SumsDifferences.pair_ceiling_entropic X Y
end SumDifferenceResults

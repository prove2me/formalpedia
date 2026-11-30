-- Prove2me | solution 1 for Auto.aux_mainTwisted_delta_converges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:51:45.606619+00:00
-- url     : https://prove2.me/submissions/3998af4d-c854-4431-9978-01c8b3170cb3

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_2f.hex_b7.Thm_Auto_aux_mainTwisted_delta_sum
public import Theorems.hex_e2.hex_62.Thm_Auto_smoothingDecomp


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Tendsto (fun N => eLpNorm
      ((aux_indicator (Set.Icc 0 1) - b.smoothingPartialSum 0) -
        ∑ q ∈ Finset.range N, aux_mainTwisted_delta b q) 2 volume)
      atTop (nhds 0) := by
  have h := smoothingDecomp b
  have heq (N : ℕ) :
      ((aux_indicator (Set.Icc 0 1) - b.smoothingPartialSum 0) -
        ∑ q ∈ Finset.range N, aux_mainTwisted_delta b q) =
        aux_indicator (Set.Icc 0 1) - b.smoothingPartialSum N := by
    rw [aux_mainTwisted_delta_sum]
    funext x
    simp
  have h' : Tendsto (fun N => eLpNorm
      (aux_indicator (Set.Icc 0 1) - b.smoothingPartialSum N) 2 volume)
      atTop (nhds 0) := by
    unfold aux_convergesInL2 at h
    convert h using 1
    funext N
    rw [show (aux_indicator (Set.Icc 0 1) - b.smoothingPartialSum N) =
        -(fun x => b.smoothingPartialSum N x - aux_indicator (Set.Icc 0 1) x) by
          funext x
          simp]
    exact eLpNorm_neg _ _ _
  simpa only [heq] using h'
end Auto

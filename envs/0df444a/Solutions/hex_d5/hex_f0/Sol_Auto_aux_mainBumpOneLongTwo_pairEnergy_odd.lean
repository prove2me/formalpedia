-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongTwo_pairEnergy_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:29.078512+00:00
-- url     : https://prove2.me/submissions/17ca233e-9bd3-43df-8aa3-d64d2074a6bc

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (phi0 phi1 : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n)
    (a : ℤ → ℝ) (r : ℕ) :
    aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1) =
      eLpNorm
        (fun x ↦ twistedAverageAtScale ((fun z => a (z + 1)) (2 * (r : ℤ)))
              (fun u ↦ phi0 u) (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale ((fun z => a (z + 1)) (2 * (r : ℤ) + 1))
              (fun u ↦ phi1 u) (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 := by
  unfold aux_mainBumpOneLongTwo_pairEnergy
  congr 5
end Auto

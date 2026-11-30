-- Prove2me | Theorems.hex_3d.hex_8e.Thm_Auto_aux_mainTwisted_phiTwo_memLp_of_phiFour_eq
-- name    : Auto.aux_mainTwisted_phiTwo_memLp_of_phiFour_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:02.108273+00:00
-- url     : https://prove2.me/theorems/3d8eb812-b01f-4359-a7ee-6458af16d907
-- title:
--   Auto: aux main Twisted phi Two mem Lp of phi Four eq
-- statement:
--   The Auto construction uses the aux main Twisted phi Two mem Lp of phi Four eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11584-L11596
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11584-L11596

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
open Filter Finset Topology

theorem Auto.aux_mainTwisted_phiTwo_memLp_of_phiFour_eq
    (b : windowBasedBumpFunctions) (k : ℤ)
    (heq : windowBasedBumpFunctions.phiTwo b k =
      -aux_oneRescaled ((2 : ℝ) ^ k) (windowBasedBumpFunctions.phiFour b k)) :
    MemLp (windowBasedBumpFunctions.phiTwo b k) 2 volume := by sorry

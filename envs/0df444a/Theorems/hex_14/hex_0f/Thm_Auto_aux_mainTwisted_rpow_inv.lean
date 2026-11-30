-- Prove2me | Theorems.hex_14.hex_0f.Thm_Auto_aux_mainTwisted_rpow_inv
-- name    : Auto.aux_mainTwisted_rpow_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:36.690148+00:00
-- url     : https://prove2.me/theorems/140f3602-e20d-5efb-9797-e1097eae97af
-- title:
--   Auto: aux main Twisted rpow inv
-- statement:
--   The Auto construction uses the aux main Twisted rpow inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12479-L12486
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12479-L12486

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
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real

theorem Auto.aux_mainTwisted_rpow_inv (q : ℕ) :
    (ENNReal.ofReal (Real.rpow 2 ((q : ℝ) / 4)))⁻¹ =
      ENNReal.ofReal (Real.rpow 2 (-((q : ℝ) / 4))) := by sorry

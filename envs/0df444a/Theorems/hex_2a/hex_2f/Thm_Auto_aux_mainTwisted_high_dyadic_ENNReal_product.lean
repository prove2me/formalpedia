-- Prove2me | Theorems.hex_2a.hex_2f.Thm_Auto_aux_mainTwisted_high_dyadic_ENNReal_product
-- name    : Auto.aux_mainTwisted_high_dyadic_ENNReal_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:56.24587+00:00
-- url     : https://prove2.me/theorems/2a2f61eb-cd87-530f-896b-2b14cf0ad3d6
-- title:
--   Auto: aux main Twisted high dyadic ENNReal product
-- statement:
--   The Auto construction uses the aux main Twisted high dyadic ENNReal product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12321-L12332
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12321-L12332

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

theorem Auto.aux_mainTwisted_high_dyadic_ENNReal_product (C : ℝ) (q : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ q) *
      ENNReal.ofReal (C * (2 : ℝ) ^ (-2 * ((q + 1 : ℕ) : ℤ))) =
      ENNReal.ofReal ((C / 4) * (1 / 2 : ℝ) ^ q) := by sorry

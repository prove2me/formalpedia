-- Prove2me | Theorems.hex_2e.hex_5c.Thm_Auto_aux_diagonalBand_partialSum
-- name    : Auto.aux_diagonalBand_partialSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:08.595193+00:00
-- url     : https://prove2.me/theorems/2e5c856b-c69c-5e18-9b33-3f3a0f9bfff5
-- title:
--   Auto: aux diagonal Band partial Sum
-- statement:
--   The Auto construction uses the aux diagonal Band partial Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1475-L1493
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1475-L1493

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_diagonalBand_partialSum
    (D : ReductionData) (hsupport : aux_frequencyDiagonalBound D) (H : ℕ) (j : ℤ) :
    (∑ h ∈ Finset.range (H + 1), aux_diagonalBandKernel D.kernel D.a h j) =
      D.kernel j - aux_largeScaleSmoothing (D.kernel j) ((2 : ℝ) ^ H * D.a j) := by sorry

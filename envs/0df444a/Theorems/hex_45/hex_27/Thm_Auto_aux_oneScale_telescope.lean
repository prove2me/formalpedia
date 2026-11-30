-- Prove2me | Theorems.hex_45.hex_27.Thm_Auto_aux_oneScale_telescope
-- name    : Auto.aux_oneScale_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:50.221933+00:00
-- url     : https://prove2.me/theorems/45273e5f-0768-5a7f-aee9-4425548419f1
-- title:
--   Auto: aux one Scale telescope
-- statement:
--   The Auto construction uses the aux one Scale telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1880-L1892
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1880-L1892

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

theorem Auto.aux_oneScale_telescope (phi : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) :
    ∀ J y, (∑ j ∈ Finset.range J,
      aux_oneScaleWindowSequence phi a (j : ℤ) y) =
        aux_liftPlaneKernel (tensorSquare (aux_windowRescale phi (a (-1)))) y -
          aux_liftPlaneKernel (tensorSquare (aux_windowRescale phi (a ((J : ℤ) - 1)))) y := by sorry

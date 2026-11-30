-- Prove2me | Theorems.hex_21.hex_7d.Thm_Auto_aux_whitney_inverseFourier_decay
-- name    : Auto.aux_whitney_inverseFourier_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:26.706841+00:00
-- url     : https://prove2.me/theorems/217db722-38c5-4f47-8fab-f3523c34c16a
-- title:
--   Auto: aux whitney inverse Fourier decay
-- statement:
--   The Auto construction uses the aux whitney inverse Fourier decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4097-L4178
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4097-L4178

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

theorem Auto.aux_whitney_inverseFourier_decay
    (q : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hqCont : ContDiff ℝ 2 q)
    (hqSupp : tsupport q ⊆ Set.Icc (-((2 : ℝ) ^ 6)) ((2 : ℝ) ^ 6))
    (hzero : ∀ xi : ℝ, ‖q xi‖ ≤ C)
    (hderiv : ∀ xi : ℝ, ‖iteratedDeriv 2 q xi‖ ≤ C) (x : ℝ) :
    ‖FourierTransformInv.fourierInv q x‖ ≤
      (2 : ℝ) ^ 9 * C * bracketBump x ^ 2 := by sorry

-- Prove2me | Theorems.hex_19.hex_e0.Thm_Auto_aux_sMultiplier_bound_orientation_one_of_diagonal
-- name    : Auto.aux_sMultiplier_bound_orientation_one_of_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:56:44.61291+00:00
-- url     : https://prove2.me/theorems/19e07282-d8e5-5f89-af05-99772c85e616
-- title:
--   Auto: aux s Multiplier bound orientation one of diagonal
-- statement:
--   This auxiliary consequence translates a diagonal-square-root estimate to the shifted second
--   scale sequences used in the `u(i)=1` part of the six-term kernel multiset.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1341-L1391
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1341-L1391

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_sMultiplier_bound_orientation_one_of_diagonal {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ)
    (horientation : γ.orientation i ≠ 0)
    (hdiagonal : ∀ x : ℝ,
      |sMultiplier γ i j x| ≤ C_diagonalSquareRoot 2 *
        (scaledBracketBump 2 (aux_sMultiplierScale γ i (j - 1)) x +
          scaledBracketBump 2 (aux_sMultiplierScale γ i j) x)) :
    ∀ x : ℝ, |sMultiplier γ i j x| ≤ 2 * C_diagonalSquareRoot 2 *
      (scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) x +
        scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) x) := by sorry

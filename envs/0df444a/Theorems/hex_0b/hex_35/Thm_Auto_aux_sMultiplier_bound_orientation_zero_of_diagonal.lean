-- Prove2me | Theorems.hex_0b.hex_35.Thm_Auto_aux_sMultiplier_bound_orientation_zero_of_diagonal
-- name    : Auto.aux_sMultiplier_bound_orientation_zero_of_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:54:55.683289+00:00
-- url     : https://prove2.me/theorems/0b35f987-5ca5-59f5-8a3a-424b9544eda0
-- title:
--   Auto: aux s Multiplier bound orientation zero of diagonal
-- statement:
--   This auxiliary consequence translates a diagonal-square-root estimate to the two maximum
--   scales used in the `u(i)=0` part of the six-term kernel multiset.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1293-L1335
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1293-L1335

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

theorem Auto.aux_sMultiplier_bound_orientation_zero_of_diagonal {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ)
    (horientation : γ.orientation i = 0)
    (hdiagonal : ∀ x : ℝ,
      |sMultiplier γ i j x| ≤ C_diagonalSquareRoot 2 *
        (scaledBracketBump 2 (aux_sMultiplierScale γ i (j - 1)) x +
          scaledBracketBump 2 (aux_sMultiplierScale γ i j) x)) :
    ∀ x : ℝ, |sMultiplier γ i j x| ≤ 2 * C_diagonalSquareRoot 2 *
      (scaledBracketBump 2 (aux_hKernelMaxScale γ i 0 j) x +
        scaledBracketBump 2 (aux_hKernelMaxScale γ i 1 j) x) := by sorry

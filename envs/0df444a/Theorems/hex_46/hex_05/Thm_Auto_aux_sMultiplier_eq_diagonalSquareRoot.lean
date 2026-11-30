-- Prove2me | Theorems.hex_46.hex_05.Thm_Auto_aux_sMultiplier_eq_diagonalSquareRoot
-- name    : Auto.aux_sMultiplier_eq_diagonalSquareRoot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:39:37.590766+00:00
-- url     : https://prove2.me/theorems/4605beac-63eb-559c-b87b-db9bed49e176
-- title:
--   Auto: aux s Multiplier eq diagonal Square Root
-- statement:
--   This auxiliary identity lets the preliminary diagonal-square-root estimates be used directly
--   for `sMultiplier`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L909-L921
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L909-L921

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

theorem Auto.aux_sMultiplier_eq_diagonalSquareRoot {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (x : ℝ) :
    sMultiplier γ i j x =
      diagonalSquareRoot (aux_sMultiplierScale γ i (j - 1))
        (aux_sMultiplierScale γ i j) x := by sorry

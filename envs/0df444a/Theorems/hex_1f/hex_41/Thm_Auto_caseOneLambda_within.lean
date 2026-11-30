-- Prove2me | Theorems.hex_1f.hex_41.Thm_Auto_caseOneLambda_within
-- name    : Auto.caseOneLambda_within
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:51:43.577973+00:00
-- url     : https://prove2.me/theorems/1f417298-b4a3-5860-a958-69c2bf6c2a87
-- title:
--   Auto: case One Lambda within
-- statement:
--   The `λ` scale lies within `Δ+h` of the original scale sequence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5112-L5131
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5112-L5131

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

theorem Auto.caseOneLambda_within {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ)
    (i : Fin γ.k) :
    WithinSequenceDistance (γ.scales i 1) (caseOneLambda γ ι i)
      (geometricDelta γ + ι.1.1.natAbs) := by sorry

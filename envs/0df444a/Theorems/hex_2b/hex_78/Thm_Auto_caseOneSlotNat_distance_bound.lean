-- Prove2me | Theorems.hex_2b.hex_78.Thm_Auto_caseOneSlotNat_distance_bound
-- name    : Auto.caseOneSlotNat_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:55:59.366981+00:00
-- url     : https://prove2.me/theorems/2b78592b-8d5d-5a0d-b6ca-5ebdeb234833
-- title:
--   Auto: case One Slot Nat distance bound
-- statement:
--   The Auto construction uses the case One Slot Nat distance bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5374-L5385
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5374-L5385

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

theorem Auto.caseOneSlotNat_distance_bound {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hpositive : 0 < ι.1.1) (b : ℕ) :
    sequencePairDistance (caseOneSlotNat γ ι i b).1 ≤
      ((2 * (geometricDelta γ + ι.1.1.natAbs) : ℕ) : WithTop ℕ) := by sorry

-- Prove2me | Theorems.hex_1b.hex_80.Thm_Auto_caseOneExactSlotOf_distance_bound
-- name    : Auto.caseOneExactSlotOf_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:54:33.249302+00:00
-- url     : https://prove2.me/theorems/1b80af17-925e-5df5-9612-96e69927688a
-- title:
--   Auto: case One Exact Slot Of distance bound
-- statement:
--   Each of the five exact slots has base-pair distance at most `2(Δ+h)`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5275-L5321
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5275-L5321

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

theorem Auto.caseOneExactSlotOf_distance_bound {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hpositive : 0 < ι.1.1)
    (q : SequencePair × Fin 2) (hq : q ∈ aux_hKernelGaussianMultiset γ i) (r : Fin 5) :
    sequencePairDistance (caseOneExactSlotOf (caseOneLambda γ ι i) q r).1 ≤
      ((2 * (geometricDelta γ + ι.1.1.natAbs) : ℕ) : WithTop ℕ) := by sorry

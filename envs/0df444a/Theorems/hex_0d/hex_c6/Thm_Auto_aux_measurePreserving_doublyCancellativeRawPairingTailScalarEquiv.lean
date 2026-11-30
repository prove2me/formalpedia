-- Prove2me | Theorems.hex_0d.hex_c6.Thm_Auto_aux_measurePreserving_doublyCancellativeRawPairingTailScalarEquiv
-- name    : Auto.aux_measurePreserving_doublyCancellativeRawPairingTailScalarEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:23.314825+00:00
-- url     : https://prove2.me/theorems/0dc6f052-28f6-493b-9302-fb317f1d1953
-- title:
--   Auto: aux measure Preserving doubly Cancellative Raw Pairing Tail Scalar Equiv
-- statement:
--   Haar preservation of the scalarization of the final one-dimensional tail.
--   This is an auxiliary change-of-variables fact for the raw pairing shear.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8125-L8134
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8125-L8134

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_doublyCancellativeRawPairingTailScalarEquiv
    (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeRawPairingTailScalarEquiv k)
      volume volume := by sorry

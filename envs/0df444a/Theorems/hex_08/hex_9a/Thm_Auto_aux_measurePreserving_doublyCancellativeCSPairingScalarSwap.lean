-- Prove2me | Theorems.hex_08.hex_9a.Thm_Auto_aux_measurePreserving_doublyCancellativeCSPairingScalarSwap
-- name    : Auto.aux_measurePreserving_doublyCancellativeCSPairingScalarSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:29:44.087497+00:00
-- url     : https://prove2.me/theorems/089abdea-7965-5871-ab49-fb728feea5a6
-- title:
--   Auto: aux measure Preserving doubly Cancellative CSPairing Scalar Swap
-- statement:
--   Haar preservation of the scalar swap used by
--   `aux_doublyCancellativeCSPairingScalarSwap` in the proof of
--   `doublyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7560-L7580
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7560-L7580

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

theorem Auto.aux_measurePreserving_doublyCancellativeCSPairingScalarSwap
    (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeCSPairingScalarSwap k) volume volume := by sorry

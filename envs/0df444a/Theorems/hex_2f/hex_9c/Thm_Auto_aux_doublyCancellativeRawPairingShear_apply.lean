-- Prove2me | Theorems.hex_2f.hex_9c.Thm_Auto_aux_doublyCancellativeRawPairingShear_apply
-- name    : Auto.aux_doublyCancellativeRawPairingShear_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:30:32.15992+00:00
-- url     : https://prove2.me/theorems/2f9cc11d-41fb-5035-bee8-d6a34bed58fb
-- title:
--   Auto: aux doubly Cancellative Raw Pairing Shear apply
-- statement:
--   Literal coordinate formula for `aux_doublyCancellativeRawPairingShear`; it is
--   the substitution used to turn the inner kernel integral into the second
--   scalar bracket of the raw doubly-cancellative pairing.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8100-L8119
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8100-L8119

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

theorem Auto.aux_doublyCancellativeRawPairingShear_apply (k : ℕ)
    (y : RealVector (k + 1) × RealVector (k + 1))
    (t q : ℝ) (x : RealVector (k + 1 + 1 - (k + 1))) :
    aux_doublyCancellativeRawPairingShear k ((y, (t, x)), q) =
      ((y, (t, fun _ => x ⟨0, by omega⟩ - q)), x ⟨0, by omega⟩) := by sorry

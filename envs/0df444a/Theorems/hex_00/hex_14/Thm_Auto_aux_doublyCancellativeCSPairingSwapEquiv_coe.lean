-- Prove2me | Theorems.hex_00.hex_14.Thm_Auto_aux_doublyCancellativeCSPairingSwapEquiv_coe
-- name    : Auto.aux_doublyCancellativeCSPairingSwapEquiv_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:20.657136+00:00
-- url     : https://prove2.me/theorems/0014525e-b129-4328-8594-4ee948c895f0
-- title:
--   Auto: aux doubly Cancellative CSPairing Swap Equiv coe
-- statement:
--   Auxiliary identification of the measurable-equivalence swap with the raw
--   pairing-space swap, used in `aux_doublyCancellativeCSRawB2_eq_liftPrism`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7832-L7838
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7832-L7838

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

theorem Auto.aux_doublyCancellativeCSPairingSwapEquiv_coe (k : ℕ) :
    (aux_doublyCancellativeCSPairingSwapEquiv k :
      aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) →
        aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) =
      aux_doublyCancellativeCSPairingSwap k := by sorry

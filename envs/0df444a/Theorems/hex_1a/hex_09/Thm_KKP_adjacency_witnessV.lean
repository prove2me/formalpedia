-- Prove2me | Theorems.hex_1a.hex_09.Thm_KKP_adjacency_witnessV
-- name    : KKP.adjacency_witnessV
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:14.116349+00:00
-- url     : https://prove2.me/theorems/1a099fec-ac05-5f1e-95e7-0ba61c7a2584
-- title:
--   KKP: adjacency witness V
-- statement:
--   The adjacency action on the second integer vector.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L52-L70
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L52-L70

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.adjacency_witnessV (s : ℕ) (hs : 0 < s) (v : BridgeVertex s) :
    ((bridgeGraph s).adjMatrix ℝ *ᵥ witnessV s) v =
      match v with
      | .inl (i, a) => if i.val = 0 ∧ a.val = 0 then 3 * (s : ℝ) else 0
      | .inr b => 9 * (s : ℝ) + if b.val = 0 then (s : ℝ) - 1 else 0 := by sorry

-- Prove2me | Theorems.hex_24.hex_42.Thm_KKP_bridge_no_triangle
-- name    : KKP.bridge_no_triangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:49:04.780367+00:00
-- url     : https://prove2.me/theorems/244270bc-439c-507c-b47c-e74608a77fcb
-- title:
--   KKP: bridge no triangle
-- statement:
--   The bridge has no common neighbor, so belongs to no triangle.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L70-L81
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L70-L81

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
set_option autoImplicit true
@[expose] public section
public section
open KKP

theorem KKP.bridge_no_triangle (s : ℕ) (a : Fin s) :
    ¬ ∃ w, (bridgeGraph s).Adj (.inl (0, a)) w ∧
      (bridgeGraph s).Adj (.inr 0) w := by sorry

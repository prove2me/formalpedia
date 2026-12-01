-- Prove2me | Theorems.hex_0d.hex_e0.Thm_KKP_triangle_same_side
-- name    : KKP.triangle_same_side
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:48:39.694259+00:00
-- url     : https://prove2.me/theorems/0de0c7df-1a84-5d51-ad60-61279f53c355
-- title:
--   KKP: triangle same side
-- statement:
--   A triangle cannot cross the bridge.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L119-L148
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L119-L148

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
set_option autoImplicit true
@[expose] public section
public section
open KKP

theorem KKP.triangle_same_side {s : ℕ} {x y z : BridgeVertex s}
    (hxy : (bridgeGraph s).Adj x y) (hxz : (bridgeGraph s).Adj x z)
    (hyz : (bridgeGraph s).Adj y z) : x.isLeft = y.isLeft := by sorry

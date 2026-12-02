-- Prove2me | Theorems.hex_1a.hex_c8.Thm_KKP_witnesses_mixed
-- name    : KKP.witnesses_mixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:59:02.676018+00:00
-- url     : https://prove2.me/theorems/1ac819be-5af3-5fbd-9fac-698817aa247f
-- title:
--   KKP: witnesses mixed
-- statement:
--   Raw mixed adjacency form of the two integer witnesses.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L80-L83
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L80-L83

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.witnesses_mixed (s : ℕ) (hs : 0 < s) :
    witnessU s ⬝ᵥ (bridgeGraph s).adjMatrix ℝ *ᵥ witnessV s = 3 * (s : ℝ) := by sorry

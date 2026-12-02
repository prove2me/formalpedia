-- Prove2me | Theorems.hex_15.hex_86.Thm_KKP_witnessU_quadratic
-- name    : KKP.witnessU_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:59.914037+00:00
-- url     : https://prove2.me/theorems/15861f41-1686-5ac6-94dc-8e1ff434e6e8
-- title:
--   KKP: witness U quadratic
-- statement:
--   Raw quadratic form of the first integer witness.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L73-L77
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L73-L77

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.witnessU_quadratic (s : ℕ) (hs : 0 < s) :
    witnessU s ⬝ᵥ (bridgeGraph s).adjMatrix ℝ *ᵥ witnessU s = 6 * (s : ℝ) ^ 2 := by sorry

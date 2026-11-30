-- Prove2me | Theorems.hex_0c.hex_5d.Thm_BandParity_bandSum_re_modEq
-- name    : BandParity.bandSum_re_modEq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T23:13:15.173813+00:00
-- url     : https://prove2.me/theorems/0c5d040e-82b0-5740-ae02-3063bc532671
-- title:
--   Band Parity: band Sum re mod Eq
-- statement:
--   **Theorem A, real part.** `f ≡ Q (mod 4)`.
--
--   Source: https://github.com/jkfarland-bot/Bandparity/blob/890a306dcb94aaf290ca390e553f9c2ba39de246/Solution.lean#L86-L88
-- source:
--   https://github.com/jkfarland-bot/Bandparity/blob/890a306dcb94aaf290ca390e553f9c2ba39de246/Solution.lean#L86-L88

module
public import Definitions.hex_ff.hex_91.Def_BandParity
public import Definitions.hex_52.hex_0f.Def_BandParity_Solution
set_option autoImplicit true
@[expose] public section
public section
open BandParity
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
include hχ

theorem BandParity.bandSum_re_modEq (hp8 : p % 8 = 5) :
    (bandSum χ).re ≡ Q p [ZMOD 4] := by sorry

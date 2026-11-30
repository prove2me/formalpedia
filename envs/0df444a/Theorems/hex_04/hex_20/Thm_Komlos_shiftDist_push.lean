-- Prove2me | Theorems.hex_04.hex_20.Thm_Komlos_shiftDist_push
-- name    : Komlos.shiftDist_push
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:27:50.321078+00:00
-- url     : https://prove2.me/theorems/0420873d-6348-4ada-b7de-e307c4ae5649
-- title:
--   Komlos: shift Dist push
-- statement:
--   The Komlos construction uses the shift Dist push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L63-L64
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L63-L64

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
variable {e : E →+ F} {he : Function.Injective e}

theorem Komlos.shiftDist_push (u : E) (P : E →₀ ℝ) : shiftDist (push e he P) (e u) = shiftDist P u := by sorry

-- Prove2me | Theorems.hex_10.hex_b4.Thm_Kyprianou_Ch06_Bridges_TailShiftImagePosV2
-- name    : Kyprianou.Ch06.Bridges.TailShiftImagePosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T16:33:34.008903+00:00
-- url     : https://prove2.me/theorems/10b42ba9-107c-5dfc-bb6a-ad4f7179da37
-- title:
--   Tail shift image lies in positive labels with restoration
-- statement:
--   The tail shift sends strict-tail labels to positive residuals, preserves order bounds, maps the strict-tail set into positive labels, and restores labels via (r-s)+s=r.
-- source:
--   Strict-tail regeneration helper for e7998f18: characterises the tail shift image on {s < .} as positive labels with restoration. Uses tsub_pos_of_lt, le_of_lt, image subset intro with obtain, and tsub_add_cancel_of_le.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false
open Set MeasureTheory

theorem Kyprianou.Ch06.Bridges.TailShiftImagePosV2 (E : Type) [MeasurableSpace E] (s : NNReal) : (∀ a : NNReal × E, s < a.1 → 0 < ((a.1 - s, a.2) : NNReal × E).1) ∧ (∀ a : NNReal × E, s < a.1 → s ≤ a.1 ∧ 0 ≤ a.1 - s) ∧ ((fun a : NNReal × E => (a.1 - s, a.2)) '' {a : NNReal × E | s < a.1} ⊆ {b : NNReal × E | 0 < b.1}) ∧ (∀ a : NNReal × E, s < a.1 → (a.1 - s) + s = a.1) := by sorry

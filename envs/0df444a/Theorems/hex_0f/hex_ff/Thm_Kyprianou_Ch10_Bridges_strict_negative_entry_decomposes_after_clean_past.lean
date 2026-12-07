-- Prove2me | Theorems.hex_0f.hex_ff.Thm_Kyprianou_Ch10_Bridges_strict_negative_entry_decomposes_after_clean_past
-- name    : Kyprianou.Ch10.Bridges.strict_negative_entry_decomposes_after_clean_past
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:08:36.794349+00:00
-- url     : https://prove2.me/theorems/0fffa3df-c861-5b84-af1c-6623a983dbdb
-- title:
--   Strict negative passage decomposes additively after a clean past
-- statement:
--   Translation gives a bijection between original negative contact times and shifted negative contact times when there was no earlier negative value; adding a finite time commutes with the extended infimum.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Data.ENNReal.Operations

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.strict_negative_entry_decomposes_after_clean_past {Ω : Type*} (X : Time → Ω → ℝ) (w : Ω) (t : Time)
    (hPre : ∀ s : Time, s < t → 0 ≤ X s w) :
    Levy.firstStrictNegative X w =
      (t : Mass) + Levy.firstStrictNegative (fun s => X (t+s)) w := by sorry

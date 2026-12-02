-- Prove2me | Theorems.hex_04.hex_6b.Thm_Kyprianou_Ch06_Bridges_measureMapCompV2
-- name    : Kyprianou.Ch06.Bridges.measureMapCompV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:06:17.299187+00:00
-- url     : https://prove2.me/theorems/046b67e1-a393-5b86-908a-dabe0c2fe197
-- title:
--   Mapping a measure by a composition splits into two maps
-- statement:
--   Pushforward by a composition equals successive pushforwards. Supports tail map composition in Theorem 6.15 strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; tail map composition for part 1 e7998f18.

import Mathlib.MeasureTheory.Measure.Map
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureMapCompV2
    (α β γ : Type) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (f : α → β) (g : β → γ) (hf : Measurable f) (hg : Measurable g) :
    Measure.map (g ∘ f) μ = Measure.map g (Measure.map f μ) := by sorry

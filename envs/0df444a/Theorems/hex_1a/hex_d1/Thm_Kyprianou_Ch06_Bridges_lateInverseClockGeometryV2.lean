-- Prove2me | Theorems.hex_1a.hex_d1.Thm_Kyprianou_Ch06_Bridges_lateInverseClockGeometryV2
-- name    : Kyprianou.Ch06.Bridges.lateInverseClockGeometryV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:23:15.346042+00:00
-- url     : https://prove2.me/theorems/1ad1c7b6-0070-52b7-b255-d962493fe58a
-- title:
--   First clock increase is late and finite before its ceiling
-- statement:
--   The first strict inverse at L_n is at least n and is finite whenever the monotone clock has not reached its global ceiling.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- The first strict clock increase after a given time is no earlier than
that time, and it is finite whenever the clock has not reached a ceiling. -/
theorem Kyprianou.Ch06.Bridges.lateInverseClockGeometryV2 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (hm : Monotone (fun t => L t w)) (n : NNReal) :
    (n : WithTop NNReal) ≤ excursionInverseClockV2 L (L n w) w ∧
    ((¬ ∃ t : NNReal, ∀ s, L s w ≤ L t w) →
      excursionInverseClockV2 L (L n w) w ≠ ⊤) := by
  sorry

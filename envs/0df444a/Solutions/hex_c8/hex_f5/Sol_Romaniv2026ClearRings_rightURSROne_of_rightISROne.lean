-- Prove2me | solution 1 for Romaniv2026ClearRings.rightURSROne_of_rightISROne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:09:00.515314+00:00
-- url     : https://prove2.me/submissions/38927656-ae43-42eb-b702-b049f46dad11

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings

open Matrix

theorem solution {R : Type} [Ring R] (h : RightISROne R) : RightURSROne R := by
  intro a b x y hab
  obtain ⟨e, he, hau⟩ := h a b x y hab
  refine ⟨e, ⟨1, isUnit_one, ?_⟩, hau⟩
  rw [mul_one]
  exact he.eq.symm ▸ he.eq

-- Prove2me | solution 1 for NielsenSemitaLogic.initialSegments_no_collapse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:22:31.747928+00:00
-- url     : https://prove2.me/submissions/539d28de-1fee-47f0-afd7-ed764dcdae10

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover

open NielsenSemitaLogic

theorem solution : ¬ UniformCollapse initialSegments := by
  rintro ⟨K, hK⟩
  have := hK (K + 1)
  simp [initialSegments] at this

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.strictInverseClockUpperBoundV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:13:50.444132+00:00
-- url     : https://prove2.me/submissions/f3bec2b6-2341-4d97-8278-cc73b37f68fb

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- Before the strict inverse-clock epoch the clock is at most the indexed level. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (s t : NNReal)
    (hb : (t : WithTop NNReal) < excursionInverseClockV2 L s w) :
    L t w ≤ s := by
  by_contra! h
  have ht : excursionInverseClockV2 L s w ≤ (t : WithTop NNReal) := by
    unfold excursionInverseClockV2
    exact sInf_le ⟨t, h, rfl⟩
  exact (not_lt_of_ge ht) hb

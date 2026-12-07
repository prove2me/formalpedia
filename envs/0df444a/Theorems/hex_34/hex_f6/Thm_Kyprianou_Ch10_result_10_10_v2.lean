-- Prove2me | Theorems.hex_34.hex_f6.Thm_Kyprianou_Ch10_result_10_10_v2
-- name    : Kyprianou.Ch10.result_10_10_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T09:55:36.721934+00:00
-- url     : https://prove2.me/theorems/34f6bce0-3a60-577d-9e52-7d18113d6445
-- title:
--   Conditioning a spectrally positive Lévy process to stay positive
-- statement:
--   Use a canonical independent exponential clock. The survival-through-clock event alone is in the denominator. At each observation time the small-rate limit is the original-law finite-time alive law with the stated Doob density.
-- source:
--   Kyprianou (2006), Chapter 10, corrected specification.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false

theorem Kyprianou.Ch10.result_10_10_v2 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.theorem10_10_source_typeV2 X T := by
  sorry

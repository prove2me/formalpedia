-- Prove2me | solution 1 for chart_target_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:31:17.30781+00:00
-- url     : https://prove2.me/submissions/5907b57f-e548-4541-9e79-8244e808dbe4

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts

set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
theorem _root_.solution (φ : OpenPartialHomeomorph M NNReal) (h : φ.source.Nonempty) :
    φ.target.Nonempty := by
  rw [← PartialEquiv.image_source_eq_target φ.toPartialEquiv]
  exact h.image _

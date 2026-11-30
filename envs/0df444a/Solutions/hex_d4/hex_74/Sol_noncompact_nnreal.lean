-- Prove2me | solution 1 for noncompact_nnreal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:38:07.688728+00:00
-- url     : https://prove2.me/submissions/023e2c70-2eeb-4e2e-853d-e0c6f97d6404

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
import Theorems.hex_bd.hex_ea.Thm_not_compactSpace_NNReal


set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
theorem _root_.solution : NoncompactSpace NNReal := by
  have := not_compactSpace_NNReal
  exact not_compactSpace_iff.mp this

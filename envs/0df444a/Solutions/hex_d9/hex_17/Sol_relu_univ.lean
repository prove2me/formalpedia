-- Prove2me | solution 1 for relu_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:29:03.565034+00:00
-- url     : https://prove2.me/submissions/a0130620-03de-424c-921f-1a3c2dce59cf

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_5c.hex_1e.Thm_relu_proj

set_option autoImplicit true
open Function
open Set
theorem _root_.solution : (relu '' univ = univ) := by
  ext z
  simp only [image_univ, mem_range, mem_univ, iff_true]
  use z.1
  apply relu_proj

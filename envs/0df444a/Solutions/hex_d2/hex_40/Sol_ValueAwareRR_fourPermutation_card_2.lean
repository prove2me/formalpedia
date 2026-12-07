-- Prove2me | solution 2 for ValueAwareRR.fourPermutation_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:06.42341+00:00
-- url     : https://prove2.me/submissions/e9853c7d-ace9-495d-b570-9b8e0d44b836

import Mathlib
import Definitions.hex_ab.hex_54.Def_ValueAwareRR_ProxyCounterexample
set_option autoImplicit true
open ValueAwareRR
theorem solution : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

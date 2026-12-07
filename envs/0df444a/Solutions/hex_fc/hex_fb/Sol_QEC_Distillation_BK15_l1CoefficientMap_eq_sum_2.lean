-- Prove2me | solution 2 for QEC.Distillation.BK15.l1CoefficientMap_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:41:29.881119+00:00
-- url     : https://prove2.me/submissions/ee25385f-1be9-4c78-aff5-e90acab825fe

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_21.hex_6d.Def_QEC_Distillation_FifteenQubitH_Code
set_option autoImplicit false
open QEC QEC.Distillation QEC.Distillation.BK15
open QEC Coding
theorem solution (a : Fin 4 → Bit) :
    l1CoefficientMap a = ∑ j : Fin 4, a j • linearGenerator j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for N4Code.fin4_univ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:18.526503+00:00
-- url     : https://prove2.me/submissions/8bd5772a-e51a-4461-8401-62eb2e94f5fa

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
theorem solution : (Finset.univ : Finset (Fin 4)) =
    {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp

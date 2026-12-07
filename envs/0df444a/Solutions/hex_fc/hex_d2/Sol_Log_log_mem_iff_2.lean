-- Prove2me | solution 2 for Log.log_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:59.063494+00:00
-- url     : https://prove2.me/submissions/c41350f2-2ba6-45a5-b0a5-b6edcb496e68

import Definitions.hex_79.hex_81.Def_EventStructures_Prime_Configuration
import Definitions.hex_34.hex_8c.Def_EventStructures_Family_Log
import Definitions.hex_8d.hex_99.Def_EventStructures_Prime_Log
set_option autoImplicit true
variable {L : Type*} (es : PES L)
open PES
open Configuration
local infixl:50 " ## " => es.minimalConflict
open Log
theorem solution {c : Conf es} {e : es.Event} :
    e ∈ log es c ↔ e ∈ c.1 ∧ ∃ e' ∉ c.1, e ## e' := by 
  first | exact Iff.rfl | rfl | simp

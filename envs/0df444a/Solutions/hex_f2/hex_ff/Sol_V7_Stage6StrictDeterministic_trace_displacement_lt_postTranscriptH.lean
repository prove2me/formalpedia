-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.trace_displacement_lt_postTranscriptH
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:49.304117+00:00
-- url     : https://prove2.me/submissions/e85c8ee6-7254-4202-9ef2-2cfcc388bf6a

import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Theorems.hex_69.hex_19.Thm_V7_Stage6StrictDeterministic_displacement_le_traceDisplacementBound

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (method : StrictLocalMethod)
    (N : ℕ) (trace : StrictTranscript) :
    ∀ obs ∈ trace, obs.point 0 - method.x0 0 < postTranscriptH method N trace := by
  intro obs hobs
  have hbound := displacement_le_traceDisplacementBound method.x0 hobs
  have hmax : traceDisplacementBound method.x0 trace ≤
      max (traceDisplacementBound method.x0 trace)
        (method.output N trace 0 - method.x0 0) := le_max_left _ _
  unfold postTranscriptH
  linarith
end V7.Stage6StrictDeterministic

-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.traceDisplacementBound_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:14:41.327789+00:00
-- url     : https://prove2.me/submissions/9b0c3766-f74f-4c18-b122-e025a1aeceb4

import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (x0 : StrictPoint)
    (obs : StrictObservation) (trace : StrictTranscript) :
    traceDisplacementBound x0 (obs :: trace) =
      max (obs.point 0 - x0 0) (traceDisplacementBound x0 trace) := rfl
end V7.Stage6StrictDeterministic

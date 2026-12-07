-- Prove2me | solution 2 for Formalism.DoubleCosetMeasures.P.mem_cls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:26.367643+00:00
-- url     : https://prove2.me/submissions/7125a585-7297-47b7-b87b-a83a2e2a24cf

import Definitions.hex_c1.hex_68.Def_Formalism_DoubleCosetMeasures_Statement
import Definitions.hex_ba.hex_20.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_DoubleCosetEqPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.DoubleCosetMeasures Formalism.DoubleCosetMeasures.P
variable {X : Type}
theorem solution {r : Setoid X} {q : Quotient r} {y : X} :
    y ∈ cls r q ↔ Quotient.mk r y = q := by 
  exact Iff.rfl

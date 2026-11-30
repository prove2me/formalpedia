-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.causalOutput_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:44:51.581023+00:00
-- url     : https://prove2.me/submissions/07355467-1c56-4ebb-aae5-f5438a26c547

import Definitions.hex_3c.hex_be.Def_V7_Proofs_Stage6StrictDeterministic_Closure
import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace

set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (N : ℕ)
    {trace : Ω → StrictTranscript} (htrace : Measurable trace) :
    Measurable (fun ω => (method ω).output N (trace ω)) := by
  change Measurable ((fun z : Ω × StrictTranscript =>
    (method z.1).output N z.2) ∘ fun ω => (ω, trace ω))
  exact method.joint_output_measurable N |>.comp (measurable_id.prodMk htrace)
end V7.Stage7StrictRandomizedExpected

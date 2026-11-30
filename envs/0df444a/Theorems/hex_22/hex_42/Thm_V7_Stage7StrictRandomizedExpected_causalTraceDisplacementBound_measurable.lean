-- Prove2me | Theorems.hex_22.hex_42.Thm_V7_Stage7StrictRandomizedExpected_causalTraceDisplacementBound_measurable
-- name    : V7.Stage7StrictRandomizedExpected.causalTraceDisplacementBound_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:35:09.392993+00:00
-- url     : https://prove2.me/theorems/2242fbb3-845a-49f9-9d57-44d7b6377e94
-- title:
--   Stage7 Strict Randomized Expected: causal Trace Displacement Bound measurable
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the causal Trace Displacement Bound measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Displacement.lean#L34-L52
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Displacement.lean#L34-L52

import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
set_option autoImplicit true
open MeasureTheory Filter
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic

theorem V7.Stage7StrictRandomizedExpected.causalTraceDisplacementBound_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (hobserve : Measurable oracle.observe) :
    ∀ n : ℕ, Measurable (fun ω =>
      traceDisplacementBound x0 (causalTrace method x0 oracle n ω)) := by sorry

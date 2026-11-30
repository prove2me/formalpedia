-- Prove2me | Theorems.hex_03.hex_f7.Thm_GlobalTheory_SemisimpleTraceForm_idem_eq_zero_of_trace
-- name    : GlobalTheory.SemisimpleTraceForm.idem_eq_zero_of_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:50:11.885495+00:00
-- url     : https://prove2.me/theorems/03f73d36-e85f-5840-bb44-0b03bea9dd94
-- title:
--   Semisimple Trace Form: idem eq zero of trace
-- statement:
--   The Semisimple Trace Form construction uses the idem eq zero of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceFormNondegenerate.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceFormNondegenerate.lean#L9-L23

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_21.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniNilp
import Definitions.hex_9e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerate
import Definitions.hex_51.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceFormNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.TraceSemisimple
open GlobalTheory GlobalTheory.SemisimpleTraceForm

theorem GlobalTheory.SemisimpleTraceForm.idem_eq_zero_of_trace {k : Type} [Field k] [CharZero k] {n : ℕ}
    (e : Matrix (Fin n) (Fin n) k) (he : e * e = e) (ht : e.trace = 0) : e = 0 := by sorry

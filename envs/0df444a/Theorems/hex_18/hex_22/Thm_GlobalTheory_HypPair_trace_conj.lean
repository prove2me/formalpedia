-- Prove2me | Theorems.hex_18.hex_22.Thm_GlobalTheory_HypPair_trace_conj
-- name    : GlobalTheory.HypPair.trace_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:11:21.516607+00:00
-- url     : https://prove2.me/theorems/1822e5ef-b1b2-595c-9c3c-943d1e94d09a
-- title:
--   Hyp Pair: trace conj
-- statement:
--   The Hyp Pair construction uses the trace conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L228-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L228-L229

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Theorems.hex_9d.hex_db.Thm_Formalism_FourierDecayAlt_P_S6x2_trace_conj
import Theorems.hex_c1.hex_bb.Thm_Formalism_FourierDecayAlt_P_S6x4_trace_conj
import Theorems.hex_d2.hex_00.Thm_GlobalTheory_OpTrace_IsTraceClass_trace_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.LinPair MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.HypPair
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E} {δ : E}
omit [Invertible (2 : k)]

theorem GlobalTheory.HypPair.trace_conj (hq : IsQuad c δ) (z : E) : Algebra.trace k E (c z) = Algebra.trace k E z := by sorry

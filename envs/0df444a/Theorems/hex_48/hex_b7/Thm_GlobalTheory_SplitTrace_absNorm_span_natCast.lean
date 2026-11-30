-- Prove2me | Theorems.hex_48.hex_b7.Thm_GlobalTheory_SplitTrace_absNorm_span_natCast
-- name    : GlobalTheory.SplitTrace.absNorm_span_natCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:35:46.832381+00:00
-- url     : https://prove2.me/theorems/48b71833-9614-4b82-99dd-21d819e5cadd
-- title:
--   Split Trace: abs Norm span nat Cast
-- statement:
--   The Split Trace construction uses the abs Norm span nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntTraceModEqSumResiduesSplitPrime.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntTraceModEqSumResiduesSplitPrime.lean#L11-L14

import Mathlib
import Definitions.hex_d0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntTraceModEqSumResiduesSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SplitTrace
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.SplitTrace.absNorm_span_natCast (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by sorry

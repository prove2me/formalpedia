-- Prove2me | Theorems.hex_30.hex_fe.Thm_GlobalTheory_AutGrowth_ApproxId_contDiff_bumpR
-- name    : GlobalTheory.AutGrowth.ApproxId.contDiff_bumpR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:09:04.528571+00:00
-- url     : https://prove2.me/theorems/30fec196-76ed-5fe2-a171-ad794c004ec3
-- title:
--   Approx Id: cont Diff bump R
-- statement:
--   The Approx Id construction uses the cont Diff bump R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantApproxIdentityRealLieSmoothin.lean#L123-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantApproxIdentityRealLieSmoothin.lean#L123-L124

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantApproxIdentityRealLieSmoothin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.AutGrowth GlobalTheory.AutGrowth.ApproxId
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.AutGrowth.ApproxId.contDiff_bumpR (m : ℝ) : ContDiff ℝ ∞ (bumpR E a m) := by sorry

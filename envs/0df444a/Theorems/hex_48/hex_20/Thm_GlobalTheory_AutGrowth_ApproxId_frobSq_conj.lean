-- Prove2me | Theorems.hex_48.hex_20.Thm_GlobalTheory_AutGrowth_ApproxId_frobSq_conj
-- name    : GlobalTheory.AutGrowth.ApproxId.frobSq_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:09:17.288512+00:00
-- url     : https://prove2.me/theorems/482022c1-d360-56b9-aed5-52dcb4afe6f8
-- title:
--   Approx Id: frob Sq conj
-- statement:
--   The Approx Id construction uses the frob Sq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantApproxIdentityRealLieSmoothin.lean#L84-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantApproxIdentityRealLieSmoothin.lean#L84-L94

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

theorem GlobalTheory.AutGrowth.ApproxId.frobSq_conj (k : Kinf E a) (x : Lie E a) :
    frobSq E a (toL ((k : Matrix (Fin a) (Fin a) (Cinf E)) * Matrix.of x *
      ((star k : Kinf E a) : Matrix (Fin a) (Fin a) (Cinf E)))) = frobSq E a x := by sorry

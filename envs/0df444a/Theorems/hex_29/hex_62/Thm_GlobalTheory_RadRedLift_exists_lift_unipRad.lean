-- Prove2me | Theorems.hex_29.hex_62.Thm_GlobalTheory_RadRedLift_exists_lift_unipRad
-- name    : GlobalTheory.RadRedLift.exists_lift_unipRad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:08:51.907508+00:00
-- url     : https://prove2.me/theorems/29621e90-8996-545a-9d93-0f0c067103c8
-- title:
--   Rad Red Lift: exists lift unip Rad
-- statement:
--   The Rad Red Lift construction uses the exists lift unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ReductionMaxCompactInterConjRadicalContainsConj.lean#L13-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ReductionMaxCompactInterConjRadicalContainsConj.lean#L13-L38

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRepSubgroupEqZero
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_c1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionMaxCompactInterConjRadicalContainsConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic
noncomputable section
open GlobalTheory GlobalTheory.RadRedLift

theorem GlobalTheory.RadRedLift.exists_lift_unipRad (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
    [Fintype n] [DecidableEq n] (e : (Σ a, m a) ≃ n) (v : GL n 𝓀[k]) (hv : v ∈ unipRad 𝓀[k] e) :
    ∃ w : KO k n, (w : GL n k) ∈ unipRad k e ∧ GlobalTheory.LocGL.redK k n w = v := by sorry

-- Prove2me | Theorems.hex_08.hex_ee.Thm_GlobalTheory_ParabConj_mem_stdMaxParab_of_le_conjBy
-- name    : GlobalTheory.ParabConj.mem_stdMaxParab_of_le_conjBy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:30.121328+00:00
-- url     : https://prove2.me/theorems/08ee6196-7a16-5304-8077-a7384cc9a4ee
-- title:
--   Parab Conj: mem std Max Parab of le conj By
-- statement:
--   The Parab Conj construction uses the mem std Max Parab of le conj By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemStdMaxParabolicOfBlockParabolicLeConj.lean#L28-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemStdMaxParabolicOfBlockParabolicLeConj.lean#L28-L58

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRepSubgroupEqZero
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_e1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemStdMaxParabolicOfBlockParabolicLeConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic
open GlobalTheory GlobalTheory.ParabConj

theorem GlobalTheory.ParabConj.mem_stdMaxParab_of_le_conjBy (F : Type) [Field F] {r a b s : ℕ} (h : a + b = r) (d : Fin s → ℕ)
    (hd : ∑ i, d i = r) (g : GL (Fin r) F) (H : parab F (stdBlocks d hd) ≤ conjBy g (stdMaxParab F h)) :
    g ∈ stdMaxParab F h := by sorry

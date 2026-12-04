-- Prove2me | Theorems.hex_0a.hex_e9.Thm_GlobalTheory_TypeAsm_NFEx_entry_cb
-- name    : GlobalTheory.TypeAsm.NFEx.entry_cb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:55:03.085081+00:00
-- url     : https://prove2.me/theorems/0ae95fc4-5929-54f9-8b65-029a711a7b6b
-- title:
--   NFEx: entry cb
-- statement:
--   The NFEx construction uses the entry cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdaptedNormalFormRelevantTermProof.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdaptedNormalFormRelevantTermProof.lean#L21-L31

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_96.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsInvLower
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_d7.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelevantSetZeroGNotIdentity
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_96.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.NFEx
variable {K : Type} [Field K] [StarRing K]

theorem GlobalTheory.TypeAsm.NFEx.entry_cb (bs : List (K × ℕ)) (hb : ∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) (a c : ℕ) :
    Formalism.MainNotions.S.Loc.ptEntryL (bs.map cb) a c = star (Formalism.MainNotions.S.ptEntry bs a c) := by sorry

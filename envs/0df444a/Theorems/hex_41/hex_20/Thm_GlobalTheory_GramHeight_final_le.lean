-- Prove2me | Theorems.hex_41.hex_20.Thm_GlobalTheory_GramHeight_final_le
-- name    : GlobalTheory.GramHeight.final_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:14:57.874127+00:00
-- url     : https://prove2.me/theorems/4120b3b7-a2e3-543f-8ae2-49a6447d0297
-- title:
--   Gram Height: final le
-- statement:
--   The Gram Height construction uses the final le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L398-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L398-L436

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)

theorem GlobalTheory.GramHeight.final_le (Z : GramM D) {b : ℝ} (hb : 1 ≤ b) (n : ℕ)
    (hY : D.host.rdE ^ (2 * (D.R.rS + 1) ^ 2) ≤ b ^ (D.R.m ^ 2)) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : W ≤ (b ^ (D.R.m ^ 2)) ^ (2 * n + 5)) :
    W ^ D.R.f * QQ D Z ^ 2 ≤ HHZ D b ((2 * n + 7 : ℕ) : ℝ) Z := by sorry

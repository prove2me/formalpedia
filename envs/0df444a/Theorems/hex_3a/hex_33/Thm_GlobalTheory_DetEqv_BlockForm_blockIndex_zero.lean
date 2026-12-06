-- Prove2me | Theorems.hex_3a.hex_33.Thm_GlobalTheory_DetEqv_BlockForm_blockIndex_zero
-- name    : GlobalTheory.DetEqv.BlockForm.blockIndex_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:58:55.083509+00:00
-- url     : https://prove2.me/theorems/3a335806-1f47-517e-b1e5-670d31b56478
-- title:
--   Block Form: block Index zero
-- statement:
--   The Block Form construction uses the block Index zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L13-L14

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.BlockForm

theorem GlobalTheory.DetEqv.BlockForm.blockIndex_zero (x m : ℕ) (j : Fin x) : GlobalTheory.ThK.MidJac.e2 x m ⟨0, j⟩ = Fin.castAdd m j := by sorry

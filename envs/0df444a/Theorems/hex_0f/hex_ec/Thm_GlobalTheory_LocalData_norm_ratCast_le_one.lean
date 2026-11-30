-- Prove2me | Theorems.hex_0f.hex_ec.Thm_GlobalTheory_LocalData_norm_ratCast_le_one
-- name    : GlobalTheory.LocalData.norm_ratCast_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:33:06.250197+00:00
-- url     : https://prove2.me/theorems/0fec36fb-29b8-5f31-9ff9-ac16f7b5f542
-- title:
--   Local Data: norm rat Cast le one
-- statement:
--   The Local Data construction uses the norm rat Cast le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean#L44-L47

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (l : ℕ) [hl : Fact l.Prime]

theorem GlobalTheory.LocalData.norm_ratCast_le_one [CharZero K] (h : ‖(l : K)‖ < 1) {q : ℚ} (hq : ‖(q : ℚ_[l])‖ ≤ 1) :
    ‖(q : K)‖ ≤ 1 := by sorry

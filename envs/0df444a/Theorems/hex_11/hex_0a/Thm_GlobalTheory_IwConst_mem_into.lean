-- Prove2me | Theorems.hex_11.hex_0a.Thm_GlobalTheory_IwConst_mem_into
-- name    : GlobalTheory.IwConst.mem_into
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:53:46.075972+00:00
-- url     : https://prove2.me/theorems/110a8d9d-5cfc-564f-8712-2bd94e925a9a
-- title:
--   Iw Const: mem into
-- statement:
--   The Iw Const construction uses the mem into property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHsBall.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHsBall.lean#L81-L82

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
variable {n d : ℕ}

theorem GlobalTheory.IwConst.mem_into {V V' : Submodule ℂ (Fin n → ℂ)} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ into V V' ↔ ∀ y ∈ V, X *ᵥ y ∈ V' := by sorry

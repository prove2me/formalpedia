-- Prove2me | Theorems.hex_26.hex_93.Thm_GlobalTheory_IwConst_gau_nonneg
-- name    : GlobalTheory.IwConst.gau_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:03:05.882317+00:00
-- url     : https://prove2.me/theorems/26934803-183d-5049-b1d3-902815ce004b
-- title:
--   Iw Const: gau nonneg
-- statement:
--   The Iw Const construction uses the gau nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHsBall.lean#L278-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHsBall.lean#L278-L280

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

theorem GlobalTheory.IwConst.gau_nonneg {a b c e : ℕ} (EN : Fin a → Matrix (Fin n) (Fin n) ℂ) (EM : Fin b → Matrix (Fin n) (Fin n) ℂ)
    (EK : Fin c → Matrix (Fin n) (Fin n) ℂ) (EL : Fin e → Matrix (Fin n) (Fin n) ℂ)
    (v : (Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ)) : 0 ≤ gau EN EM EK EL v := by sorry

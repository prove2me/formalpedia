-- Prove2me | Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
-- name    : GlobalTheory.Orb.IsQuotMeasure.smul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:26:57.687214+00:00
-- url     : https://prove2.me/theorems/2f783f0f-5241-5195-b311-f2bb81a689fc
-- title:
--   Is Quot Measure: smul right
-- statement:
--   The Is Quot Measure construction uses the smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L53-L56

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H : Type} [Group H] [MeasurableSpace H] (T : Subgroup H) (dt : Measure T) (dh : Measure H)
variable {T dt dh}

theorem GlobalTheory.Orb.IsQuotMeasure.smul_right {ν : Measure (Quot T)} (h : IsQuotMeasure T dt dh ν) {c : ℝ≥0∞} (h0 : c ≠ 0)
    (ht : c ≠ ∞) : IsQuotMeasure T (c • dt) dh (c⁻¹ • ν) := by sorry

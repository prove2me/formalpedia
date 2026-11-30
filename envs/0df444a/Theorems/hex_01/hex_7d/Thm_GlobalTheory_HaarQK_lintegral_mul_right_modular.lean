-- Prove2me | Theorems.hex_01.hex_7d.Thm_GlobalTheory_HaarQK_lintegral_mul_right_modular
-- name    : GlobalTheory.HaarQK.lintegral_mul_right_modular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:35:50.181582+00:00
-- url     : https://prove2.me/theorems/017de6e7-f823-41ae-8cfa-582f2c2c811d
-- title:
--   Haar QK: lintegral mul right modular
-- statement:
--   The Haar QK construction uses the lintegral mul right modular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureClosedCompactDecomp.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureClosedCompactDecomp.lean#L9-L15

import Mathlib
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Topology Pointwise
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.HaarQK

theorem GlobalTheory.HaarQK.lintegral_mul_right_modular {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure] {f : H → ℝ≥0∞} (hf : Measurable f) (h : H) :
    ∫⁻ x, f (x * h) ∂ν = (modularCharacterFun h : ℝ≥0∞) * ∫⁻ x, f x ∂ν := by sorry

-- Prove2me | Theorems.hex_14.hex_30.Thm_GlobalTheory_T_iwasawa_averaging_integral_formula
-- name    : GlobalTheory.T.iwasawa_averaging_integral_formula
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:48:44.416393+00:00
-- url     : https://prove2.me/theorems/1430a544-bca4-530e-b431-a933fd96cd9b
-- title:
--   T: iwasawa averaging integral formula
-- statement:
--   The T construction uses the iwasawa averaging integral formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaAveragingIntegralFormulaStatement.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaAveragingIntegralFormulaStatement.lean#L8-L16

import Mathlib
import Definitions.hex_67.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaAveragingIntegralFormula
import Mathlib
import Definitions.hex_b3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureIwasawaQuotient
import Definitions.hex_b1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaAveragingIntegralFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iwasawa_averaging_integral_formula : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) (μG : Measure G) (μP : Measure P) (μK : Measure K) (δ : P → ℝ≥0) (b : G → ℝ≥0∞),
    IsClosed (P : Set G) → IsCompact (K : Set G) → μG.IsHaarMeasure → μP.IsHaarMeasure → μK.IsHaarMeasure →
    (∀ h : G, μG.map (· * h) = μG) → (∀ p : P, μP.map (· * p) = δ p • μP) →
    (∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) → Measurable b →
    (∀ g : G, (∫⁻ q : P, b ((q : G) * g) ∂μP) ≠ 0 ∧ (∫⁻ q : P, b ((q : G) * g) ∂μP) ≠ ∞) →
    ∀ Φ : G → ℝ≥0∞, AEMeasurable Φ μG → (∀ (p : P) (g : G), Φ ((p : G) * g) = (δ p : ℝ≥0∞) * Φ g) →
    ∀ g : G, ∫⁻ k : K, Φ ((k : G) * g) ∂μK = ∫⁻ k : K, Φ (k : G) ∂μK := by sorry

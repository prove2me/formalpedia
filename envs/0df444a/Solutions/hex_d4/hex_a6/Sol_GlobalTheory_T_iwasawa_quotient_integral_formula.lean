-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_quotient_integral_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:57:07.602826+00:00
-- url     : https://prove2.me/submissions/0ca99261-a0ca-432b-9081-597d93c7671c

import Mathlib
import Definitions.hex_32.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaQuotientIntegralFormula
import Mathlib
import Definitions.hex_3e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaQuotientIntegralFormulaStatement
import Theorems.hex_1a.hex_a7.Thm_GlobalTheory_EquivAEMeas_aemeasurable_of_equivariant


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) (μG : Measure G) (μP : Measure P) (μK : Measure K) (δ : P → ℝ≥0) (U : G → ℝ≥0∞),
    IsClosed (P : Set G) → IsCompact (K : Set G) → μG.IsHaarMeasure → μP.IsHaarMeasure → μK.IsHaarMeasure →
    (∀ h : G, μG.map (· * h) = μG) → (∀ p : P, μP.map (· * p) = δ p • μP) →
    (∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) → Measurable U → (∀ g : G, U g ≠ 0 ∧ U g ≠ ∞) →
    (∀ (p : P) (g : G), U ((p : G) * g) = (δ p : ℝ≥0∞) * U g) → (∀ p : P, (p : G) ∈ K → δ p = 1) →
    ∀ Φ : G → ℝ≥0∞, (∀ (p : P) (g : G), Φ ((p : G) * g) = (δ p : ℝ≥0∞) * Φ g) →
    AEMeasurable (fun k : K => Φ (k : G)) μK → AEMeasurable Φ μG := by
  first | exact @GlobalTheory.EquivAEMeas.aemeasurable_of_equivariant | exact GlobalTheory.EquivAEMeas.aemeasurable_of_equivariant | (intros; apply GlobalTheory.EquivAEMeas.aemeasurable_of_equivariant <;> assumption)
end _root_.GlobalTheory.T

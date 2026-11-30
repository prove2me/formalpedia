-- Prove2me | Theorems.hex_01.hex_69.Thm_GlobalTheory_SnMass_ProdQuot_map_eq
-- name    : GlobalTheory.SnMass.ProdQuot.map_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:00:16.797129+00:00
-- url     : https://prove2.me/theorems/0169562e-214f-56b1-aa71-8d717d537688
-- title:
--   Prod Quot: map eq
-- statement:
--   The Prod Quot construction uses the map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHaarMeasureOfSigmaFinite.lean#L71-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHaarMeasureOfSigmaFinite.lean#L71-L89

import Mathlib
import Definitions.hex_e7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableLintegralCosetEqOneClosedSubgrou
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.ProdQuot

theorem GlobalTheory.SnMass.ProdQuot.map_eq {G : Type} [Group G] [MeasurableSpace G] (μG μ ν : Measure G) {b : G → ℝ≥0} (hb : Measurable b)
    (h1 : ∀ g, ∫⁻ s, (b (s * g) : ℝ≥0∞) ∂μ = 1)
    (hν : ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μG = ∫⁻ x, ∫⁻ s, f (s * x) ∂μ ∂ν)
    {F : G → ℂ} (hF : Measurable F) (hi : ∀ᵐ s ∂μ, ∀ x, F (s * x) = F x) :
    ν.map F = (μG.withDensity fun x => b x).map F := by sorry

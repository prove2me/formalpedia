-- Prove2me | Theorems.hex_26.hex_52.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_indicator_char_of_ne_50a5b6256749
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_indicator_char_of_ne_50a5b6256749
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:49.845188+00:00
-- url     : https://prove2.me/theorems/26529054-37b6-5473-a055-d09a24d3a2f8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral indicator char of ne 50a5b6256749: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral indicator char of n
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral indicator char of ne 50a5b6256749 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral indicator char of ne 50a5b6256749 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralIndicatorCharOfTrivial.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralIndicatorCharOfTrivial.lean#L23-L38

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_cd.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_NonarchimedeanSelfdualMeasurePi
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_indicator_char_of_ne_50a5b6256749 (μ : Measure G) [μ.IsAddLeftInvariant] (H : AddSubgroup G)
    (χ : G → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) {h : G} (hh : h ∈ H) (hne : χ h ≠ 1) :
    ∫ x, (H : Set G).indicator χ x ∂μ = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«integral_indicator_char_of_ne» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_indicator_char_of_ne_50a5b6256749

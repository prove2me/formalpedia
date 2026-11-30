-- Prove2me | Theorems.hex_04.hex_ed.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_exists_section
-- name    : GlobalTheory.CompanionTheory.SW.OrbitSection.exists_section
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:14:55.03544+00:00
-- url     : https://prove2.me/theorems/04ed6f8a-dc8d-57f3-9440-56855468589c
-- title:
--   Orbit Section: exists section
-- statement:
--   The Orbit Section construction uses the exists section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneGramMeasurableSection.lean#L131-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneGramMeasurableSection.lean#L131-L227

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b4.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorInvolutionAlgebraPropertiesStatement
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_f5.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneGramMeasurableSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.OrbitSection

theorem GlobalTheory.CompanionTheory.SW.OrbitSection.exists_section {W G : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    [SecondCountableTopology W] [T2Space W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] (g₁ : G) (Z : Set W) (hZ : IsClosed Z)
    (P : G → W → Prop)
    (loc : ∀ y₀ ∈ Z, ∃ U : Set W, IsOpen U ∧ y₀ ∈ U ∧ ∃ f : W → G,
      ContinuousOn f (U ∩ Z) ∧ ∀ y ∈ U ∩ Z, P (f y) y) :
    ∃ s : W → G, Measurable s ∧ (∀ y ∈ Z, P (s y) y) ∧
      ∀ C : Set W, IsCompact C → ∃ C' : Set G, IsCompact C' ∧ ∀ y ∈ C, y ∈ Z → s y ∈ C' := by sorry

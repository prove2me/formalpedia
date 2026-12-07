-- Prove2me | Theorems.hex_2e.hex_f7.Thm_GlobalTheory_CompanionTheory_IwaHaar_measure_eq_of_coset
-- name    : GlobalTheory.CompanionTheory.IwaHaar.measure_eq_of_coset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:47.334573+00:00
-- url     : https://prove2.me/theorems/2ef7deed-a317-5eca-842c-6ae1d6d8f986
-- title:
--   Iwa Haar: measure eq of coset
-- statement:
--   The Iwa Haar construction uses the measure eq of coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaHaarMeasureDecomposition.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaHaarMeasureDecomposition.lean#L59-L77

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaHaar
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.CompanionTheory.IwaHaar.measure_eq_of_coset (K : Subgroup G) (hK : IsOpen (K : Set G)) (ρ : Measure G)
    [IsFiniteMeasure ρ] (hρ0 : ρ Set.univ ≠ 0) (hρK : ∀ᵐ k ∂ρ, k ∈ K)
    (hρ : ∀ k ∈ K, ρ.map (k * ·) = ρ)
    (μ₁ μ₂ : Measure G) [SFinite μ₁] [SFinite μ₂]
    (h₁ : ∀ k ∈ K, μ₁.map (· * k) = μ₁) (h₂ : ∀ k ∈ K, μ₂.map (· * k) = μ₂)
    (hc : ∀ g, μ₁ {h | g⁻¹ * h ∈ K} = μ₂ {h | g⁻¹ * h ∈ K}) : μ₁ = μ₂ := by sorry

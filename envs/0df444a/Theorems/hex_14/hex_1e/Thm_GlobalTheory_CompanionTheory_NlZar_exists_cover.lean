-- Prove2me | Theorems.hex_14.hex_1e.Thm_GlobalTheory_CompanionTheory_NlZar_exists_cover
-- name    : GlobalTheory.CompanionTheory.NlZar.exists_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:00:31.923968+00:00
-- url     : https://prove2.me/theorems/141e5874-48f8-55a4-93c9-4168ca6bcbac
-- title:
--   Nl Zar: exists cover
-- statement:
--   The Nl Zar construction uses the exists cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L115-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L115-L149

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar

theorem GlobalTheory.CompanionTheory.NlZar.exists_cover {A : Type} [CommRing A] {X : Scheme.{0}} (y : Spec (CommRingCat.of A) ⟶ X) (𝒱 : Set X.Opens)
    (h : ∀ x, ∃ V ∈ 𝒱, y x ∈ V) :
    ∃ (m : ℕ) (s : Fin m → A), Ideal.span (Set.range s) = ⊤ ∧ ∀ k, ∃ V ∈ 𝒱, ∀ (A' : Type) [CommRing A'] (g : A →+* A'),
      IsUnit (g (s k)) → ⊤ ≤ (Spec.map (CommRingCat.ofHom g) ≫ y) ⁻¹ᵁ V := by sorry

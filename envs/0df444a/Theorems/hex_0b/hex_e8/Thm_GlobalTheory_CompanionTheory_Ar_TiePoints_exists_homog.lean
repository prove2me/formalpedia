-- Prove2me | Theorems.hex_0b.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_exists_homog
-- name    : GlobalTheory.CompanionTheory.Ar.TiePoints.exists_homog
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:50:40.333084+00:00
-- url     : https://prove2.me/theorems/0be8165d-bdb5-491b-be59-bf883d831cf4
-- title:
--   Tie Points: exists homog
-- statement:
--   The Tie Points construction uses the exists homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalRingPointsExistsUnique.lean#L60-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalRingPointsExistsUnique.lean#L60-L95

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.TiePoints.exists_homog {K : Type} [Fintype K] {J : K → Type} (c : ∀ k, J k)
    (f : MvPolynomial (Σ k, J k) ℤ) :
    ∃ (F : MvPolynomial (Σ k, J k) ℤ) (d : ℕ), ∀ (S : Type) [CommRing S] [Algebra ℤ S] (v s : (Σ k, J k) → S)
      (e : K → S), (∀ k, s ⟨k, c k⟩ = 1) → (∀ p, v p = s p * e p.1) →
        aeval v F = (∏ k, e k ^ d) * aeval s f := by sorry

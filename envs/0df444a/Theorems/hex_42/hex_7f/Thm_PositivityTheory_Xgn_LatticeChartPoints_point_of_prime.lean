-- Prove2me | Theorems.hex_42.hex_7f.Thm_PositivityTheory_Xgn_LatticeChartPoints_point_of_prime
-- name    : PositivityTheory.Xgn.LatticeChartPoints.point_of_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:57:25.72114+00:00
-- url     : https://prove2.me/theorems/427f986f-33b8-5f09-92c8-debd26b2071c
-- title:
--   Lattice Chart Points: point of prime
-- statement:
--   The Lattice Chart Points construction uses the point of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LatticeChartPoints.lean#L58-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LatticeChartPoints.lean#L58-L94

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_a8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembership
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_1c.hex_0f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeChartPoints
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeChartPoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type}

theorem PositivityTheory.Xgn.LatticeChartPoints.point_of_prime (C : Cpt ξ → Prop)
    (A : Type) [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime] (O : Type) [CommRing O]
    [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω]
    (B : Subalgebra ℤ Ω) (R : Subalgebra O Ω) (hle : ∀ a ∈ B, a ∈ R)
    (hpt : ∀ I : Ideal B, I.IsPrime → ∃ q, C q ∧ ∀ s : B, s ∉ I ↔ unitAt ξ q (s : Ω))
    (hreg : ∀ a ∈ B, ∀ q, C q → a ∈ regAt ξ q)
    (hconst : ∀ a : A, algebraMap A Ω a ∈ B)
    (hloc : ∀ t ∈ R, ∃ s : A, s ∉ m ∧ algebraMap A Ω s * t ∈ B)
    (P : Ideal R) (hP : P.IsPrime) :
    ∃ q : Cpt ξ, C q ∧ (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) ∧
      ∀ s : R, s ∉ P ↔ unitAt ξ q (s : Ω) := by sorry

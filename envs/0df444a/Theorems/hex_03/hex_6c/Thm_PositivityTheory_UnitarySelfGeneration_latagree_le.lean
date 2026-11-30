-- Prove2me | Theorems.hex_03.hex_6c.Thm_PositivityTheory_UnitarySelfGeneration_latagree_le
-- name    : PositivityTheory.UnitarySelfGeneration.latagree_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:51:28.844558+00:00
-- url     : https://prove2.me/theorems/036cbccf-1038-47ae-86eb-3f060d17abf5
-- title:
--   Unitary Self Generation: latagree le
-- statement:
--   The Unitary Self Generation construction uses the latagree le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LatticesAgreeOfHeightOne.lean#L11-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LatticesAgreeOfHeightOne.lean#L11-L73

import Mathlib
import Definitions.hex_51.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_QuadraticCharacterPrescribedPlaces
import Definitions.hex_fa.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosedStatement
import Definitions.hex_e0.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPointLocalizationPrimeStatement
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_a8.hex_01.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LatticesAgreeOfHeightOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.latagree_le (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) [IsLocallyNoetherian X]
    (hξ : IsCptGen ξ) (T : Set (Cpt ξ)) (hT : ∀ p ∈ T, ∀ q : Cpt ξ, q.1 ⤳ p.1 → q ∈ T)
    (hn : ∀ p ∈ T, IsIntegrallyClosed (X.presheaf.stalk p.1)) (E : Type) [AddCommGroup E] [Module Ω E]
    (L L' : Lat ξ E) (r : ℕ) (V : Submodule Ω E) (hL : L.IsVBOn T r V) (hL' : L'.IsVBOn T r V)
    (h1 : ∀ p ∈ T, ringKrullDim (X.presheaf.stalk p.1) = 1 → L p = L' p) (p : Cpt ξ) (hp : p ∈ T) :
    L' p ≤ L p := by sorry

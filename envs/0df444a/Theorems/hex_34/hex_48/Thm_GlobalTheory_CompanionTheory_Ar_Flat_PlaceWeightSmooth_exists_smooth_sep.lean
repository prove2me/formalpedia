-- Prove2me | Theorems.hex_34.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_exists_smooth_sep
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.exists_smooth_sep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:05:10.308885+00:00
-- url     : https://prove2.me/theorems/34488020-a4a1-5aa3-be6c-b543be704c3c
-- title:
--   Place Weight Smooth: exists smooth sep
-- statement:
--   The Place Weight Smooth construction uses the exists smooth sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPlaceWeightConjInvariant.lean#L275-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPlaceWeightConjInvariant.lean#L275-L302

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo Topology Filter Set
open scoped Manifold
open GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.exists_smooth_sep {A E : Type} [Finite A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : A → Set E) (hS : ∀ a, IsClosed (S a))
    (hd : ∀ a b, a ≠ b → Disjoint (S a) (S b)) (t : A → ℝ) :
    ∃ v : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v ∧ ∀ a, ∀ᶠ x in 𝓝ˢ (S a), v x = t a := by sorry

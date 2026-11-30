-- Prove2me | Theorems.hex_3a.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_ptOver_smul
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.ptOver_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:18.876715+00:00
-- url     : https://prove2.me/theorems/3adf2d84-44e8-4b2e-b259-3b98f786ba18
-- title:
--   Place Weight Smooth: pt Over smul
-- statement:
--   The Place Weight Smooth construction uses the pt Over smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPlaceWeightConjInvariant.lean#L170-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPlaceWeightConjInvariant.lean#L170-L178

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.ptOver_smul {y : (Σ k, ι k) → Ω} {φ : F →+* Ω} {σ : F →+* ℂ} {z : (Σ k, ι k) → ℂ}
    (hz : PtOver y φ σ z) (c : K → ℂ) (hc : ∀ k, c k ≠ 0) :
    PtOver y φ σ (fun p => c p.1 * z p) := by sorry

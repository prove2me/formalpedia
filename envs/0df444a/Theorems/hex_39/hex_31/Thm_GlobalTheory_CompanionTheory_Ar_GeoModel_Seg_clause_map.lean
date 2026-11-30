-- Prove2me | Theorems.hex_39.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_Seg_clause_map
-- name    : GlobalTheory.CompanionTheory.Ar.GeoModel.Seg.clause_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:49:40.763064+00:00
-- url     : https://prove2.me/theorems/3931504c-86c8-54e8-9a50-1e66ba84e23b
-- title:
--   Seg: clause map
-- statement:
--   The Seg construction uses the clause map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelBoundaryCoords.lean#L65-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelBoundaryCoords.lean#L65-L83

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPts
import Definitions.hex_e2.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSncModelOfPatchesStatement
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogeneousFormNonvanishingPoint
import Definitions.hex_6c.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelBoundaryCoords
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.GeoModel
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoModel GlobalTheory.CompanionTheory.Ar.GeoModel.Seg
open MvPolynomial GlobalTheory.CompanionTheory.Ar.SegreChart
variable {K : Type} [Fintype K] {J : K → Type} {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.GeoModel.Seg.clause_map {σ τ Ω : Type} [Field Ω] [Algebra ℚ Ω] (S : Subalgebra ℚ Ω) (v : σ → Ω) (hv : ∀ p, v p ∈ S)
    (v₁ : τ → Ω) (φ : MvPolynomial τ ℤ →ₐ[ℤ] MvPolynomial σ ℤ) (hφ : ∀ g, aeval v (φ g) = aeval v₁ g)
    (I : Ideal (MvPolynomial τ ℤ)) (q : Ideal S) :
    (∀ g ∈ I.map φ, ∀ s : S, (s : Ω) = aeval v g → s ∈ q) ↔
      ∀ g ∈ I, ∀ s : S, (s : Ω) = aeval v₁ g → s ∈ q := by sorry

-- Prove2me | Theorems.hex_00.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_lieModel_transport
-- name    : GlobalTheory.CompanionTheory.Ar.EigRank.lieModel_transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:50.303082+00:00
-- url     : https://prove2.me/theorems/008f9787-7430-5c61-823a-55bfa53df83d
-- title:
--   Eig Rank: lie Model transport
-- statement:
--   The Eig Rank construction uses the lie Model transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenLatticeConstantRank.lean#L55-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenLatticeConstantRank.lean#L55-L70

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraSide
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigRank

theorem GlobalTheory.CompanionTheory.Ar.EigRank.lieModel_transport : ∀ (S S₁ S₂ : Scheme.{0}) (G : Over S) (G₁ : Over S₁) (G₂ : Over S₂) [GrpObj G] [GrpObj G₁] [GrpObj G₂] (f₁ : S₁ ⟶ S) (f₂ : S₂ ⟶ S) (φ₁ : G₁.left ⟶ G.left) (φ₂ : G₂.left ⟶ G.left), IsGrpPullback G₁ G f₁ φ₁ → IsGrpPullback G₂ G f₂ φ₂ → ∀ (R : Type) [CommRing R] (x₁ : Sp R ⟶ S₁) (x₂ : Sp R ⟶ S₂), x₁ ≫ f₁ = x₂ ≫ f₂ → ∀ (V : Type) [AddCommGroup V] [Module R V] (M₁ : LieModel G₁ x₁ V) (O : Type) [CommRing O] (a₁ : O → (G₁ ⟶ G₁)) (a₂ : O → (G₂ ⟶ G₂)) (b : O → (G ⟶ G)) (ρ : O →+* Module.End R V), (∀ a, (a₁ a).left ≫ φ₁ = φ₁ ≫ (b a).left) → (∀ a, (a₂ a).left ≫ φ₂ = φ₂ ≫ (b a).left) → M₁.IsActOf a₁ ρ → ∃ M₂ : LieModel G₂ x₂ V, M₂.IsActOf a₂ ρ := by sorry

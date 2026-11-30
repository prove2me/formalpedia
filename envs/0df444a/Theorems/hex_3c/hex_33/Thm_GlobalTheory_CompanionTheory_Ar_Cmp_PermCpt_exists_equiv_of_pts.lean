-- Prove2me | Theorems.hex_3c.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_exists_equiv_of_pts
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.exists_equiv_of_pts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:37:15.418825+00:00
-- url     : https://prove2.me/theorems/3c336f4e-f73d-5b6a-95d1-b2a50953ba62
-- title:
--   Perm Cpt: exists equiv of pts
-- statement:
--   The Perm Cpt construction uses the exists equiv of pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTiesDistinctGeneric.lean#L55-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTiesDistinctGeneric.lean#L55-L80

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_c5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTiesDistinctGeneric
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
open Limits

theorem GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.exists_equiv_of_pts {X : Scheme.{0}} {K₁ K₂ : Type} [Field K₁] [Field K₂] (x₁ : Sp K₁ ⟶ X) (x₂ : Sp K₂ ⟶ X)
    (h : genPt x₁ = genPt x₂) (b₁ : Function.Bijective (Scheme.stalkClosedPointTo x₁).hom)
    (b₂ : Function.Bijective (Scheme.stalkClosedPointTo x₂).hom) :
    ∃ ψ : K₂ ≃+* K₁, spMap ψ.toRingHom ≫ x₂ = x₁ := by sorry

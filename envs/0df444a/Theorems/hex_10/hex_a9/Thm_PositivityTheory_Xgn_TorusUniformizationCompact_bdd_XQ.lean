-- Prove2me | Theorems.hex_10.hex_a9.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_bdd_XQ
-- name    : PositivityTheory.Xgn.TorusUniformizationCompact.bdd_XQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:58:37.188677+00:00
-- url     : https://prove2.me/theorems/10a9b9d6-8f58-5e20-be71-5133f6cf2944
-- title:
--   Torus Uniformization Compact: bdd XQ
-- statement:
--   The Torus Uniformization Compact construction uses the bdd XQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationCompact.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationCompact.lean#L112-L125

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompact
open GlobalTheory.CompanionTheory.Ar.RootHt

theorem PositivityTheory.Xgn.TorusUniformizationCompact.bdd_XQ {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {β : Type} {F : Filter β}
    {p : β → (Sp ℂ ⟶ XQ X)} (h : ∀ t, t ∈ bdd F (fun i => p i ≫ XQ.fst X) U) (t : Γ(XQ X, XQ.fst X ⁻¹ᵁ U)) :
    t ∈ bdd F p (XQ.fst X ⁻¹ᵁ U) := by sorry

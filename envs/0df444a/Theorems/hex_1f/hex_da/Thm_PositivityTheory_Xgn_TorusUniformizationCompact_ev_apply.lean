-- Prove2me | Theorems.hex_1f.hex_da.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_ev_apply
-- name    : PositivityTheory.Xgn.TorusUniformizationCompact.ev_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:44:52.752287+00:00
-- url     : https://prove2.me/theorems/1fda6828-2eb1-5c12-a093-c1eb7ef7857c
-- title:
--   Torus Uniformization Compact: ev apply
-- statement:
--   The Torus Uniformization Compact construction uses the ev apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationCompact.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationCompact.lean#L19-L20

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

theorem PositivityTheory.Xgn.TorusUniformizationCompact.ev_apply {S : Scheme.{0}} (U : S.Opens) (z : Sp ℂ ⟶ S) (hz : centre z ∈ U) (t : Γ(S, U)) :
    ev U z hz t = (Scheme.stalkClosedPointTo z).hom (S.presheaf.germ U (centre z) hz t) := by sorry

-- Prove2me | Theorems.hex_03.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_snd_ev_tr
-- name    : GlobalTheory.CompanionTheory.Ar.InvDer.snd_ev_tr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:12:28.403275+00:00
-- url     : https://prove2.me/theorems/030956b3-4493-5dee-b163-087eb594c4ce
-- title:
--   Inv Der: snd ev tr
-- statement:
--   The Inv Der construction uses the snd ev tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SpecMapCompAppLE.lean#L262-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SpecMapCompAppLE.lean#L262-L265

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.InvDer
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
variable (v : epsAt (𝟙 (Sp R)) ⟶ G) (hv : IsTanAt G (𝟙 (Sp R)) v) {V : G.left.Opens} (hV : IsAffineOpen V)

theorem GlobalTheory.CompanionTheory.Ar.InvDer.snd_ev_tr {C : Type} [CommRing C] (y : Sp C ⟶ G.left) (h : ⊤ ≤ y ⁻¹ᵁ V) (h' : ⊤ ≤ (tr v y) ⁻¹ᵁ V)
    (g : Γ(G.left, V)) : (ev (tr v y) V h' g).snd = ev y V h (der v hv hV g) := by sorry

-- Prove2me | Theorems.hex_01.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_JetCmp_jet_cmp_ring
-- name    : GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp.jet_cmp_ring
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:18:25.568629+00:00
-- url     : https://prove2.me/theorems/017b42c2-81b2-54b4-887f-116371800c7c
-- title:
--   Jet Cmp: jet cmp ring
-- statement:
--   The Jet Cmp construction uses the jet cmp ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionRatioOverlap.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionRatioOverlap.lean#L34-L54

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Definitions.hex_08.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionRatioOverlap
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
open GlobalTheory.CompanionTheory.Ar.InvDer
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.InvDer GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp

theorem GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp.jet_cmp_ring {B K : Type} [CommRing B] [Field K] (D : B →+ B)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (e : B →+* K) (r : ℕ) (c a a' : Fin r → B) (u : B)
    (hc : ∀ j g, D (c j * g) = c j * D g) (hu : e u ≠ 0) (ha : ∀ j, a j = u * a' j) (i : ℕ)
    (h : ∀ k < i, ∑ j, e (c j) * e (D^[k] (a j)) = 0) :
    ∑ j, e (c j) * e (D^[i] (a j)) = e u * ∑ j, e (c j) * e (D^[i] (a' j)) := by sorry

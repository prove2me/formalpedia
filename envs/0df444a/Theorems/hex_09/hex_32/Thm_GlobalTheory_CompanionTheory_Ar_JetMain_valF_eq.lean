-- Prove2me | Theorems.hex_09.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_valF_eq
-- name    : GlobalTheory.CompanionTheory.Ar.JetMain.valF_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:40:40.629139+00:00
-- url     : https://prove2.me/theorems/09327914-70af-5f31-b292-677a14554adb
-- title:
--   Jet Main: val F eq
-- statement:
--   The Jet Main construction uses the val F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIntegralJetBasis.lean#L233-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIntegralJetBasis.lean#L233-L234

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Definitions.hex_29.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationHolUnifTangentStatement
import Definitions.hex_69.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IteratedDerivativeFactorStatement
import Definitions.hex_05.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionRatioOverlapStatement
import Definitions.hex_1e.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetC
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4d.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIntegralJetBasis
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.JetMain
open Filter

theorem GlobalTheory.CompanionTheory.Ar.JetMain.valF_eq {F : Type} [Field F] {X : Scheme.{0}} (y : Sp F ⟶ X) (U : X.Opens) (h : ⊤ ≤ y ⁻¹ᵁ U) (g : Γ(X, U)) :
    valF y U g = ev y U h g := by sorry

-- Prove2me | Theorems.hex_37.hex_20.Thm_P2M_GlobalTheory_CompanionTheory_Ar_InvDer_valAt__pull_1a9186fe263b
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_InvDer_valAt__pull_1a9186fe263b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:19:47.467381+00:00
-- url     : https://prove2.me/theorems/3720bb67-db2e-5730-86b3-7e88cd559cb7
-- title:
--   P2 M Global Theory Companion Theory Ar Inv Der val At  pull 1a9186fe263b: P2 M Global Theory Companion Theory Ar Inv Der val At  pull 1a9186fe263b
-- statement:
--   The P2 M Global Theory Companion Theory Ar Inv Der val At  pull 1a9186fe263b construction uses the P2 M Global Theory Companion Theory Ar Inv Der val At  pull 1a9186fe263b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationHolUnifTangent.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationHolUnifTangent.lean#L23-L30

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Definitions.hex_61.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationHolUnifTangent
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.InvDer

theorem P2M_GlobalTheory_CompanionTheory_Ar_InvDer_valAt__pull_1a9186fe263b {Y Y' : Scheme.{0}} (x : Sp ℂ ⟶ Y) (ψ : Y ⟶ Y') (U : Y'.Opens) (f : Γ(Y', U)) :
    valAt' x (ψ ⁻¹ᵁ U) (ψ.app U f) = valAt' (x ≫ ψ) U f := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«InvDer».«valAt'_pull» := P2M_GlobalTheory_CompanionTheory_Ar_InvDer_valAt__pull_1a9186fe263b

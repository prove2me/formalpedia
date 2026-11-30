-- Prove2me | Theorems.hex_18.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_isTan_comp
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.isTan_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:50:04.766846+00:00
-- url     : https://prove2.me/theorems/18a85c79-db64-503f-8f60-37f3a0f14797
-- title:
--   Arch: is Tan comp
-- statement:
--   The Arch construction uses the is Tan comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartIntegralLattice.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartIntegralLattice.lean#L30-L35

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_de.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelComplexBaseChange
import Definitions.hex_96.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbedding
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOver
import Definitions.hex_75.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartBaseChangeAltBis
import Definitions.hex_0c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeExistsStatement
import Definitions.hex_5f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeActionStatement
import Definitions.hex_17.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOverLieModelBaseChangeStatement
import Definitions.hex_9f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianBundleFibreTangentStatement
import Definitions.hex_90.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieValuePullbackFieldExtStatement
import Definitions.hex_d2.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedGramDetPositiveStatement
import Definitions.hex_46.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenComponentMapCompatStatement
import Definitions.hex_87.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedFamilyBasisChangeStatement
import Definitions.hex_59.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartIntegralLattice
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.isTan_comp {S : Scheme.{0}} {G G' : Over S} [GrpObj G] [GrpObj G'] (f : G ⟶ G') [IsMonHom f] {R : Type}
    [CommRing R] {x : Sp R ⟶ S} {v : epsAt x ⟶ G} (h : IsTanAt G x v) : IsTanAt G' x (v ≫ f) := by sorry

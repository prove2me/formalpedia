-- Prove2me | Theorems.hex_16.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_logIdx_congr
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.logIdx_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:45:33.619713+00:00
-- url     : https://prove2.me/theorems/160f4a99-3f81-5c77-8936-10e79b766214
-- title:
--   Pt Ht: log Idx congr
-- statement:
--   The Pt Ht construction uses the log Idx congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspIntersectionHeight.lean#L153-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspIntersectionHeight.lean#L153-L156

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_8f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemWeightRightStatement
import Definitions.hex_09.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionDatumDegreeSumStatement
import Definitions.hex_b9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactDatumIntersectionStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_96.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbedding
import Definitions.hex_ff.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRatioProductFormula
import Definitions.hex_54.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocal
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartIntegralPointAltBis
import Definitions.hex_c5.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartIntegralLatticeStatement
import Definitions.hex_7e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataAbelianPartBoundStatement
import Definitions.hex_85.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompatStatement
import Definitions.hex_41.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorLatticeCoordDegreeStatement
import Definitions.hex_7f.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeFromLocalMatricesStatement
import Definitions.hex_f6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspIntersectionHeight
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.logIdx_congr {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (F : Submodule R V) {A₁ A₂ : Type}
    (b : A₁ → V) (b' : A₂ → V) (h : Set.range b = Set.range b') : logIdx F b = logIdx F b' := by sorry

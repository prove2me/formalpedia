-- Prove2me | Theorems.hex_42.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TopHt_mem_mcPts_of_ptsOver
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.TopHt.mem_mcPts_of_ptsOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:46:13.272484+00:00
-- url     : https://prove2.me/theorems/428110f9-de0e-5d17-b9e2-fad79b42fce9
-- title:
--   Top Ht: mem mc Pts of pts Over
-- statement:
--   The Top Ht construction uses the mem mc Pts of pts Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspHeightUpper.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspHeightUpper.lean#L107-L114

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_12.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVarietyStatement
import Definitions.hex_b4.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspIntersectionFiniteStatement
import Definitions.hex_96.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspIntersectionHeightStatement
import Definitions.hex_2a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBoundStatement
import Definitions.hex_23.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsOverNumberFieldStatement
import Definitions.hex_97.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PhiDegFibLatLeOfIsOFamilyOfIsAdaptedStatement
import Definitions.hex_63.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFamilyExistsOnEigenspaceStatement
import Definitions.hex_b7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightDominatesEventuallyStatement
import Definitions.hex_61.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PZhangLowerX
import Definitions.hex_62.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtComplexEmbedding
import Definitions.hex_7d.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspHeightUpper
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
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TopHt
open MvPolynomial
variable {K : Type} [Fintype K] {Jx : K → Type} [∀ k, Fintype (Jx k)]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.TopHt.mem_mcPts_of_ptsOver {P : Ideal (MRing Jx)} {L : Type} [Field L] (σ : L →+* ℂ) {w : (Σ k, Jx k) → L}
    (hw : w ∈ Small.ptsOver L P) : (fun p => σ (w p)) ∈ mcPts P := by sorry

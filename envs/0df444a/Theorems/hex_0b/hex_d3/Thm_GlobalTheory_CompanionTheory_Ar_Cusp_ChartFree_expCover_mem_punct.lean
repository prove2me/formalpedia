-- Prove2me | Theorems.hex_0b.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ChartFree_expCover_mem_punct
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.ChartFree.expCover_mem_punct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T08:26:12.60007+00:00
-- url     : https://prove2.me/theorems/0bd31c88-4108-5e58-9750-8d059c7e8d40
-- title:
--   Chart Free: exp Cover mem punct
-- statement:
--   The Chart Free construction uses the exp Cover mem punct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComponentDataHodgeBound.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComponentDataHodgeBound.lean#L25-L40

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_63.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionBoundStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_d1.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExpDerivativeLie
import Definitions.hex_9c.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartHodgeComponentLocalStatement
import Definitions.hex_86.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLogPeriodFamilyStatement
import Definitions.hex_90.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicEndomorphismFamilyStatement
import Definitions.hex_4c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsModuleStructureStatement
import Definitions.hex_59.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartHodgeMapStatement
import Definitions.hex_c5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianFamilyHodgeLatticeStatement
import Definitions.hex_d3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentLabelFrameStatement
import Definitions.hex_1e.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicPointsOfComponentStatement
import Definitions.hex_54.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeBound
import Theorems.hex_c7.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Link_expCover_mem_punct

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ChartFree

theorem GlobalTheory.CompanionTheory.Ar.Cusp.ChartFree.expCover_mem_punct {n a : ℕ} (h : a ≤ n) {w : Fin n → ℂ} (hw : w ∈ GroundTheory.Heights₂.Heights.Regular.logCover h) :
    GroundTheory.Heights₂.Heights.Regular.expCover a w ∈ Flat.punct n a 1 := by sorry

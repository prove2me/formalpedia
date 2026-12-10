-- Prove2me | Theorems.hex_14.hex_48.Thm_PositivityTheory_Xgp_c_bm_exists_local_logR_le
-- name    : PositivityTheory.Xgp.c_bm_exists_local.logR_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:10:39.778494+00:00
-- url     : https://prove2.me/theorems/14488cb6-7821-5a8a-bf88-4dec3db95f7f
-- title:
--   c bm exists local: log R le
-- statement:
--   The c bm exists local construction uses the log R le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsLocal.lean#L26-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsLocal.lean#L26-L70

import Mathlib
import Definitions.hex_ef.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalPairSumGramBoundStatement
import Definitions.hex_8b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPuncturedStatement
import Definitions.hex_7a.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramComparisonBoundStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_9c.hex_20.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsSumframe
import Definitions.hex_9b.hex_d8.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticRecentre
import Definitions.hex_05.hex_08.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_InBlockChartOfInChart
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_3e.hex_ac.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsLocal
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
open GlobalTheory.CompanionTheory.Ar.HodgeMetric Filter Topology

theorem PositivityTheory.Xgp.c_bm_exists_local.logR_le {n a : ℕ} {w₀ w : Fin n → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} {m : Fin n → ℕ} (hm : ∀ i ∈ S, 1 ≤ m i) (hw : ‖w‖ ≤ 2) (hS : ∀ i ∈ S, w i ≠ 0)
    (ha : ∀ i : Fin n, (i : ℕ) < a → π.symm i ∈ S ∧ w₀ (π.symm i) = 0) :
    (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖uncentre w₀ ρ π w i‖ ^ 2) else 0) ≤ rLoc S m w := by sorry

-- Prove2me | Theorems.hex_15.hex_b7.Thm_P2M_LevelTowerAlt_Comparison__mh_inv_2a7a4155e823
-- name    : P2M_LevelTowerAlt_Comparison__mh_inv_2a7a4155e823
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:27.637891+00:00
-- url     : https://prove2.me/theorems/15b734df-5738-55a0-ab47-2e344b83b5b9
-- title:
--   P2 M Level Tower Alt Comparison  mh inv 2a7a4155e823: P2 M Level Tower Alt Comparison  mh inv 2a7a4155e823
-- statement:
--   The P2 M Level Tower Alt Comparison  mh inv 2a7a4155e823 construction uses the P2 M Level Tower Alt Comparison  mh inv 2a7a4155e823 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MhChange.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MhChange.lean#L17-L25

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_35.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionBound
import Definitions.hex_93.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeDegree
import Definitions.hex_15.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorWedgeDetChangeStatement
import Definitions.hex_c0.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalHodgeMetricLogFormulaStatement
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_b2.hex_4d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MhChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂

theorem P2M_LevelTowerAlt_Comparison__mh_inv_2a7a4155e823 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ} {b₀ b : Fin r → V}
    {T : Matrix (Fin r) (Fin r) Ω} (h : ∀ k, b k = ∑ k', T k' k • b₀ k') (hT : T.det ≠ 0) (k : Fin r) :
    b₀ k = ∑ k', T⁻¹ k' k • b k' := by sorry

alias «LevelTowerAlt».«Comparison₂».«mh_inv» := P2M_LevelTowerAlt_Comparison__mh_inv_2a7a4155e823

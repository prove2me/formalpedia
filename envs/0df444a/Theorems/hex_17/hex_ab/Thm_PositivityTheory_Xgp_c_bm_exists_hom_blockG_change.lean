-- Prove2me | Theorems.hex_17.hex_ab.Thm_PositivityTheory_Xgp_c_bm_exists_hom_blockG_change
-- name    : PositivityTheory.Xgp.c_bm_exists_hom.blockG_change
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:28.09296+00:00
-- url     : https://prove2.me/theorems/17ab420e-47fe-53e7-bb95-44f88295a66c
-- title:
--   c bm exists hom: block G change
-- statement:
--   The c bm exists hom construction uses the block G change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsHom.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsHom.lean#L54-L71

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_34.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFramesStatement
import Definitions.hex_ca.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixConjugationStatement
import Definitions.hex_e8.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConjugatePointSameCentreStatement
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_RefNorm
import Definitions.hex_6c.hex_20.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBlockpos
import Definitions.hex_dc.hex_3a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsGram
import Definitions.hex_b0.hex_ba.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsHom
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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {R : Type} [CommRing R] {p q : ℕ}

theorem PositivityTheory.Xgp.c_bm_exists_hom.blockG_change {Γ Γ' Rz Rz' : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hΓ : Γ.PosDef) (hΓ' : Γ'.PosDef)
    (bR : IsBlockDiag p Rz) (bR' : IsBlockDiag p Rz') (e : Rz' * Rz = 1)
    (eo : omBlock Γ' = (omBlock Rz')ᵀᴴ * omBlock Γ * (omBlock Rz')ᵀ)
    (ew : wBlock Γ' = (wBlock Rz)ᴴ * wBlock Γ * wBlock Rz) : blockG Γ' = Rzᴴ * blockG Γ * Rz := by sorry

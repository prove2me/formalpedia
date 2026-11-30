-- Prove2me | Theorems.hex_00.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_PB_BMx_wBlock_blockG
-- name    : GlobalTheory.CompanionTheory.Ar.PB.BMx.wBlock_blockG
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:00:08.644448+00:00
-- url     : https://prove2.me/theorems/00327faf-6f49-56ed-9e29-9f15eab01439
-- title:
--   BMx: w Block block G
-- statement:
--   The BMx construction uses the w Block block G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/OmHeightslockG.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/OmHeightslockG.lean#L17-L19

import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi

theorem GlobalTheory.CompanionTheory.Ar.PB.BMx.wBlock_blockG {p q : ℕ} (Γ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : wBlock (blockG Γ) = wBlock Γ := by sorry

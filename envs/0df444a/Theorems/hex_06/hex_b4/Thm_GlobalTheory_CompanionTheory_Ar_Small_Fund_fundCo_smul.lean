-- Prove2me | Theorems.hex_06.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Small_Fund_fundCo_smul
-- name    : GlobalTheory.CompanionTheory.Ar.Small.Fund.fundCo_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:05:11.092688+00:00
-- url     : https://prove2.me/theorems/06b41513-4d59-5ee7-ab38-ac46f3164f2b
-- title:
--   Fund: fund Co smul
-- statement:
--   The Fund construction uses the fund Co smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SumFundCoMulSumIic.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SumFundCoMulSumIic.lean#L17-L19

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.Fund

theorem GlobalTheory.CompanionTheory.Ar.Small.Fund.fundCo_smul {N : ℕ} (c : ℝ) (f : Fin N → ℝ) (i : Fin N) : fundCo (c • f) i = c * fundCo f i := by sorry

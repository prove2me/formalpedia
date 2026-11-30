-- Prove2me | Theorems.hex_0c.hex_dc.Thm_PositivityTheory_Xgp_poly_towt_bound_abs_coeff_le
-- name    : PositivityTheory.Xgp.poly_towt_bound.abs_coeff_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:09:31.058917+00:00
-- url     : https://prove2.me/theorems/0cdc8caa-946a-426a-9ff3-15b0aaeee6eb
-- title:
--   poly towt bound: abs coeff le
-- statement:
--   The poly towt bound construction uses the abs coeff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPolyTowtBound.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPolyTowtBound.lean#L8-L13

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_1a.hex_01.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPolyTowtBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.poly_towt_bound

theorem PositivityTheory.Xgp.poly_towt_bound.abs_coeff_le {σ : Type} (P : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    |coeff m P| ≤ ∑ d ∈ P.support, |coeff d P| := by sorry

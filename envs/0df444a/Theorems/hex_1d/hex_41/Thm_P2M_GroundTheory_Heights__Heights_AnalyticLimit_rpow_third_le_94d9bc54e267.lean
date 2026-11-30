-- Prove2me | Theorems.hex_1d.hex_41.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_rpow_third_le_94d9bc54e267
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_rpow_third_le_94d9bc54e267
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:12:25.015993+00:00
-- url     : https://prove2.me/theorems/1d41e2b6-8979-452b-b082-2220bc5905f4
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit rpow third le 94d9bc54e267: P2 M Ground Theory Heights  Heights Analytic Limit rpow third le 94d9bc54e267
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit rpow third le 94d9bc54e267 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit rpow third le 94d9bc54e267 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Convergence.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Convergence.lean#L14-L38

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_37.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Convergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_rpow_third_le_94d9bc54e267 {t : ℝ} (ht : 0 < t) (hℓ : Real.exp 1 ≤ ell t) (n : ℕ) :
    t ^ (1 / 3 : ℝ) ≤ 2 * (Real.log (ell t) ^ n / ell t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«rpow_third_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_rpow_third_le_94d9bc54e267

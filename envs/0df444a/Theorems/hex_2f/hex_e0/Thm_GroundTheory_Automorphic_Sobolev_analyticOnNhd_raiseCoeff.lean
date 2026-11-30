-- Prove2me | Theorems.hex_2f.hex_e0.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_raiseCoeff
-- name    : GroundTheory.Automorphic.Sobolev.analyticOnNhd_raiseCoeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:18:55.18124+00:00
-- url     : https://prove2.me/theorems/2fe0c1fb-fb37-57b2-b4a4-85cb9e13621f
-- title:
--   Sobolev: analytic On Nhd raise Coeff
-- statement:
--   The Sobolev construction uses the analytic On Nhd raise Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L110-L117

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.analyticOnNhd_raiseCoeff {Ω : Set 𝔼} (m : ℕ) {a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ}
    (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω) (k : ℕ) (J : Fin k → Fin n) :
    AnalyticOnNhd ℝ (raiseCoeff m a k J) Ω := by sorry

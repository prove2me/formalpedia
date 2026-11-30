-- Prove2me | Theorems.hex_26.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_continuous_hsD
-- name    : GroundTheory.Automorphic.Sobolev.continuous_hsD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:00:05.946562+00:00
-- url     : https://prove2.me/theorems/269af0d5-0fc1-55ff-9651-374bfb57f181
-- title:
--   Sobolev: continuous hs D
-- statement:
--   The Sobolev construction uses the continuous hs D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L259-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L259-L262

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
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
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.continuous_hsD {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) : Continuous (hsD k f) := by sorry

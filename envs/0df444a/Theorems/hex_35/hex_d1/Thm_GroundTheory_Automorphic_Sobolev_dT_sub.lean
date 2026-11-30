-- Prove2me | Theorems.hex_35.hex_d1.Thm_GroundTheory_Automorphic_Sobolev_dT_sub
-- name    : GroundTheory.Automorphic.Sobolev.dT_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:01:39.10359+00:00
-- url     : https://prove2.me/theorems/35d152de-e8e2-424d-a120-f6be2ac48be0
-- title:
--   Sobolev: d T sub
-- statement:
--   The Sobolev construction uses the d T sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L146-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L146-L151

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

theorem GroundTheory.Automorphic.Sobolev.dT_sub {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {k : ℕ}
    (v : Fin k → 𝔼) : dT v (fun y ↦ f y - g y) = fun x ↦ dT v f x - dT v g x := by sorry

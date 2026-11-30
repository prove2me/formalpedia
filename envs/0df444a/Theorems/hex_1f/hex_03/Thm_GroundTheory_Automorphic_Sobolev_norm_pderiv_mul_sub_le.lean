-- Prove2me | Theorems.hex_1f.hex_03.Thm_GroundTheory_Automorphic_Sobolev_norm_pderiv_mul_sub_le
-- name    : GroundTheory.Automorphic.Sobolev.norm_pderiv_mul_sub_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:18:56.509167+00:00
-- url     : https://prove2.me/theorems/1f038f9b-7e47-4449-9d04-3e39bfcaa073
-- title:
--   Sobolev: norm pderiv mul sub le
-- statement:
--   The Sobolev construction uses the norm pderiv mul sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SqrtSumPdTMulSubLe.lean#L144-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SqrtSumPdTMulSubLe.lean#L144-L155

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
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

theorem GroundTheory.Automorphic.Sobolev.norm_pderiv_mul_sub_le {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (α : Fin n → ℕ) (x : 𝔼) :
    ‖pderiv α (fun y ↦ f y * g y) x - f x * pderiv α g x‖ ≤
      ∑ ij ∈ (antidiagonal (mabs α)).filter (fun ij ↦ 0 < ij.1),
        ((mabs α).choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 g x := by sorry

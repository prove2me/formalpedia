-- Prove2me | Theorems.hex_16.hex_8f.Thm_GroundTheory_Automorphic_Sobolev_memLp_two_of_continuous_hasCompactSupport
-- name    : GroundTheory.Automorphic.Sobolev.memLp_two_of_continuous_hasCompactSupport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:02:48.86978+00:00
-- url     : https://prove2.me/theorems/168f5bb0-d16a-40ef-9124-ff8d09ffc30f
-- title:
--   Sobolev: mem Lp two of continuous has Compact Support
-- statement:
--   The Sobolev construction uses the mem Lp two of continuous has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L72-L74

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.memLp_two_of_continuous_hasCompactSupport {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) : MemLp f 2 volume := by sorry

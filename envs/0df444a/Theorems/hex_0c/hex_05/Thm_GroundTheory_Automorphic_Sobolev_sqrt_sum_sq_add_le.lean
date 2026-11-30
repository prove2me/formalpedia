-- Prove2me | Theorems.hex_0c.hex_05.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_add_le
-- name    : GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_add_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:02:58.461609+00:00
-- url     : https://prove2.me/theorems/0c05a95a-1a99-491f-aeb8-0bbe341c6095
-- title:
--   Sobolev: sqrt sum sq add le
-- statement:
--   The Sobolev construction uses the sqrt sum sq add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L22-L29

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
variable {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_add_le (x y : ι → ℝ) :
    Real.sqrt (∑ i, (x i + y i) ^ 2) ≤ Real.sqrt (∑ i, x i ^ 2) + Real.sqrt (∑ i, y i ^ 2) := by sorry

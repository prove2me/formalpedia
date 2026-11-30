-- Prove2me | Theorems.hex_3c.hex_02.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_le_sum
-- name    : GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_le_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:05.713709+00:00
-- url     : https://prove2.me/theorems/3c0251d7-2470-451a-ae51-4e33505c05bd
-- title:
--   Sobolev: sqrt sum sq le sum
-- statement:
--   The Sobolev construction uses the sqrt sum sq le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L56-L64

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

theorem GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_le_sum {ι τ : Type*} [Fintype ι] (T : Finset τ) (x : ι → ℝ) (c : τ → ℝ)
    (y : τ → ι → ℝ) (hc : ∀ t ∈ T, 0 ≤ c t) (hx : ∀ i, |x i| ≤ ∑ t ∈ T, c t * y t i) :
    Real.sqrt (∑ i, x i ^ 2) ≤ ∑ t ∈ T, c t * Real.sqrt (∑ i, y t i ^ 2) := by sorry

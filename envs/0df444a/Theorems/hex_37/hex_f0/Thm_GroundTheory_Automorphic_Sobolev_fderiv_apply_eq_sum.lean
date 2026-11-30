-- Prove2me | Theorems.hex_37.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_fderiv_apply_eq_sum
-- name    : GroundTheory.Automorphic.Sobolev.fderiv_apply_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:19:32.632325+00:00
-- url     : https://prove2.me/theorems/37f0fb33-48f6-4cde-9eb6-aeb621e1f1e1
-- title:
--   Sobolev: fderiv apply eq sum
-- statement:
--   The Sobolev construction uses the fderiv apply eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L123-L126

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

theorem GroundTheory.Automorphic.Sobolev.fderiv_apply_eq_sum (f : 𝔼 → ℂ) (x v : 𝔼) :
    fderiv ℝ f x v = ∑ j, ((v j : ℝ) : ℂ) * fderiv ℝ f x (ev j) := by sorry

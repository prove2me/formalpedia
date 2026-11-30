-- Prove2me | Theorems.hex_17.hex_f8.Thm_GlobalTheory_exists_finite_affine_refinement
-- name    : GlobalTheory.exists_finite_affine_refinement
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:25:43.059152+00:00
-- url     : https://prove2.me/theorems/17f8204a-e2fa-4adf-8f96-e434d50bbc67
-- title:
--   Global Theory: exists finite affine refinement
-- statement:
--   The Global Theory construction uses the exists finite affine refinement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqBasicOpen.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqBasicOpen.lean#L42-L57

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X : Scheme.{0}}

theorem GlobalTheory.exists_finite_affine_refinement [CompactSpace X] {M : LB X} (hM : M.IsLB) :
    ∃ (α : Type) (_ : Fintype α) (W : α → X.Opens) (i : α → M.ι),
      (∀ a, IsAffineOpen (W a)) ∧ (∀ a, W a ≤ M.U (i a)) ∧ ∀ y : X, ∃ a, y ∈ W a := by sorry

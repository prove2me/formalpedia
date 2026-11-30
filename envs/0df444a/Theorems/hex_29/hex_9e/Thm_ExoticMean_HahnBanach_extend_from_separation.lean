-- Prove2me | Theorems.hex_29.hex_9e.Thm_ExoticMean_HahnBanach_extend_from_separation
-- name    : ExoticMean.HahnBanach.extend_from_separation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:36.08408+00:00
-- url     : https://prove2.me/theorems/299e6ad0-d2bd-5d25-9744-4a9dc69a61f7
-- title:
--   Hahn Banach: extend from separation
-- statement:
--   Hahn--Banach applied to the coefficient of `e`, without presupposing a
--   choice of direct-sum decomposition. The separation estimate itself proves
--   that the coefficient is well-defined.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean#L258-L324
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean#L258-L324

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open ExoticMean ExoticMean.HahnBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ExoticMean.HahnBanach.extend_from_separation (e : E) (W : Submodule ℝ E)
    (hsep : ∀ c : ℝ, ∀ w ∈ W, |c| ≤ ‖c • e + w‖) :
    ∃ m : E →L[ℝ] ℝ,
      ‖m‖ ≤ 1 ∧ m e = 1 ∧ ∀ w ∈ W, m w = 0 := by sorry

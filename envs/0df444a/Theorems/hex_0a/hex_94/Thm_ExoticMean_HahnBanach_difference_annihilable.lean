-- Prove2me | Theorems.hex_0a.hex_94.Thm_ExoticMean_HahnBanach_difference_annihilable
-- name    : ExoticMean.HahnBanach.difference_annihilable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:22.042605+00:00
-- url     : https://prove2.me/theorems/0a942eac-8db8-5a89-adba-316078ff2f8a
-- title:
--   Hahn Banach: difference annihilable
-- statement:
--   The Hahn Banach construction uses the difference annihilable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean#L207-L220
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean#L207-L220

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

theorem ExoticMean.HahnBanach.difference_annihilable (R : Action E) (e : E) (V : Submodule ℝ E)
    (he : ∀ a, R.T a e = e)
    (hV : ∀ a x, x ∈ V → R.T a x ∈ V) (a : ℝ) (x : E) :
    R.T a x - x ∈ annihilable R e V := by sorry

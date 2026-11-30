-- Prove2me | Theorems.hex_41.hex_84.Thm_ExoticMean_HahnBanach_Averager_cesaro_difference
-- name    : ExoticMean.HahnBanach.Averager.cesaro_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:15.963772+00:00
-- url     : https://prove2.me/theorems/4184b349-91b3-5e69-aa18-6316908c2499
-- title:
--   Averager: cesaro difference
-- statement:
--   The Averager construction uses the cesaro difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean#L130-L151
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean#L130-L151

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
open ExoticMean.HahnBanach.Averager
variable {R : Action E} {e : E} {V : Submodule ℝ E}

theorem ExoticMean.HahnBanach.Averager.cesaro_difference (R : Action E) (e : E) (V : Submodule ℝ E)
    (he : ∀ a, R.T a e = e)
    (hV : ∀ a x, x ∈ V → R.T a x ∈ V)
    (a : ℝ) (N : ℕ) (hN : 0 < N) (x : E) :
    (cesaro R e V he hV a N hN).op (R.T a x - x) =
      (N : ℝ)⁻¹ • (R.T ((N : ℝ) * a) x - x) := by sorry

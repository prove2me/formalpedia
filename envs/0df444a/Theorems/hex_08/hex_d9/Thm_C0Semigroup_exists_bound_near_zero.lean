-- Prove2me | Theorems.hex_08.hex_d9.Thm_C0Semigroup_exists_bound_near_zero
-- name    : C0Semigroup.exists_bound_near_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:55.616713+00:00
-- url     : https://prove2.me/theorems/08d9938e-3def-5fa2-b470-aeb32204b0f2
-- title:
--   C0 Semigroup: exists bound near zero
-- statement:
--   First step: `‖T t‖ ≤ M` on some interval `[0, τ]` (Banach–Steinhaus).
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean#L49-L77
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean#L49-L77

module
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
set_option autoImplicit true
@[expose] public section
public section
open Filter Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
open C0Semigroup
variable (S : C0Semigroup 𝕜 X)

theorem C0Semigroup.exists_bound_near_zero [CompleteSpace X] :
    ∃ τ > 0, ∃ M ≥ 1, ∀ t, 0 ≤ t → t ≤ τ → ‖S.T t‖ ≤ M := by sorry

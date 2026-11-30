-- Prove2me | Theorems.hex_0e.hex_7f.Thm_Phillips_norm_diagonal_tendsto_zero
-- name    : Phillips.norm_diagonal_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:15.455758+00:00
-- url     : https://prove2.me/theorems/0e7f861e-99be-4c2f-ba9c-f2c6d1764f9e
-- title:
--   Phillips: norm diagonal tendsto zero
-- statement:
--   Vector-valued version of `diagonal_tendsto_zero`: if `A_n a → 0` for every `a ∈ ℓ^∞`,
--   then `‖A_n e_n‖ → 0`. (A norming functional is chosen for each `A_n e_n`.)
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L709-L745
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L709-L745

module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
open Phillips
open Filter
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem Phillips.norm_diagonal_tendsto_zero
    (A : ℕ → (Linfty 𝕜 →L[𝕜] X))
    (hA : ∀ a : Linfty 𝕜,
      Tendsto (fun n => A n a) atTop (𝓝 0)) :
    Tendsto (fun n => ‖A n (e n)‖) atTop (𝓝 0) := by sorry

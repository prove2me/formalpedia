-- Prove2me | Theorems.hex_11.hex_45.Thm_SeveralComplexVariables_norm_sub_le_sum_of_update
-- name    : SeveralComplexVariables.norm_sub_le_sum_of_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:16.737508+00:00
-- url     : https://prove2.me/theorems/114583bf-0aa7-4817-b855-8ab62630ad9d
-- title:
--   Several Complex Variables: norm sub le sum of update
-- statement:
--   Coordinate variation bounds telescope to a joint bound on a product set. This also
--   includes the empty product, where every function is constant.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean#L31-L53
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean#L31-L53

module
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Calculus.MeanValue
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical NNReal Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
omit [NormedSpace ℂ F]

theorem SeveralComplexVariables.norm_sub_le_sum_of_update {s : ι → Set ℂ} {f : (ι → ℂ) → F} {C : ℝ}
    (hf : ∀ z ∈ Set.pi univ s, ∀ i, ∀ w ∈ s i,
      ‖f (update z i w) - f z‖ ≤ C * ‖w - z i‖)
    {x y : ι → ℂ} (hx : x ∈ Set.pi univ s) (hy : y ∈ Set.pi univ s) :
    ‖f y - f x‖ ≤ ∑ i, C * ‖y i - x i‖ := by sorry

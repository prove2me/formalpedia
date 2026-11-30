-- Prove2me | solution 1 for GlobalTheory.finrank_le_card_of_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:13:20.882025+00:00
-- url     : https://prove2.me/submissions/a6c6e6c0-e2e1-4794-881a-07d63a60ac9f

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution (S : Finset n) (W : Submodule ℂ (n → ℂ))
    (h : ∀ x ∈ W, (∀ k ∈ S, x k = 0) → x = 0) : Module.finrank ℂ W ≤ S.card := by
  let f : W →ₗ[ℂ] (S → ℂ) := (LinearMap.funLeft ℂ ℂ (Subtype.val : S → n)).comp W.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (h x x.2 fun k hk => congrFun hx ⟨k, hk⟩)
  simpa using LinearMap.finrank_le_finrank_of_injective hf
end GlobalTheory

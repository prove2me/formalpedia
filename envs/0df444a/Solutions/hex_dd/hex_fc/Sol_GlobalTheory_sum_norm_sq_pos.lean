-- Prove2me | solution 1 for GlobalTheory.sum_norm_sq_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:34:20.966416+00:00
-- url     : https://prove2.me/submissions/423df353-19c4-4006-8dbc-c0454c5c14f9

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
namespace GlobalTheory
theorem _root_.solution {x : n → ℂ} (hx : x ≠ 0) : 0 < ∑ k, ‖x k‖ ^ 2 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨k, Finset.mem_univ k, by have : x k ≠ 0 := hk; positivity⟩
end GlobalTheory

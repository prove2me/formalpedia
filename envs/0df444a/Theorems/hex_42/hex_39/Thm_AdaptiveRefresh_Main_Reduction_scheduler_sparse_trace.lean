-- Prove2me | Theorems.hex_42.hex_39.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sparse_trace
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sparse_trace
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T00:50:38.322574+00:00
-- url     : https://prove2.me/theorems/42392616-623e-5b82-8691-1499eabbb06d
-- title:
--   Complete exact execution on the scheduler's sparse branch
-- statement:
--   When the entire input graph fits the sparse output budget, the branch terminates, returns a permutation of the live graph at every output, and satisfies the initial and update work bounds.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_52.hex_58.Def_AdaptiveRefresh_Main_Reduction_SchedulerSparseSteps

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sparse_trace :
  ∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hs : n = 0 ∨ m ≤ n)
    (hG : ValidGraph n G) (hcap : G.length ≤ m),
    ∃ (k : ℕ) (first : Snapshot) (rest : List Snapshot),
      let s := interaction (unweightedSchedulerProgram child) n m r T ε G false S ω k
      s.done = true ∧ s.outputs = first::rest ∧ first.work ≤ 100*(n+m+1) ∧
      ∀ j o, s.outputs[j]? = some o →
        ValidGraph n o.G ∧ o.G.length ≤ m ∧ o.H.Perm o.G ∧
        o.work ≤ first.work+100*(j+1) := by sorry

end AdaptiveRefresh.Main.Reduction

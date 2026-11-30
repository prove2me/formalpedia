-- Prove2me | solution 1 for SplitDeliveryVRPTW.Known.exists_optimal_elementary_routes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:43.691316+00:00
-- url     : https://prove2.me/submissions/8eae0147-a0bc-4263-a04e-5d3235a7b7e2

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution
import Theorems.hex_3e.hex_2e.Thm_SplitDeliveryVRPTW_Known_exists_optimal_elementary_no_shared_pair

namespace SplitDeliveryVRPTW.Known

variable {n : ℕ} {I : Instance n}

end SplitDeliveryVRPTW.Known

open SplitDeliveryVRPTW.Known

theorem solution {n : ℕ} (I : Instance n)
    (hTri : I.TriangleInequality) (hFeas : ∃ S : Solution I, S.Feasible) :
    ∃ S : Solution I, S.IsOptimal ∧ ∀ f, (S.routes f).visits.Nodup := by
  obtain ⟨S, hS, hel, -⟩ := exists_optimal_elementary_no_shared_pair I hTri hFeas
  exact ⟨S, hS, hel⟩

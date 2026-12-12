-- Prove2me | solution 1 for KSumFreeDilatesSharp.listNodup_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:21:24.34352+00:00
-- url     : https://prove2.me/submissions/fd86feb5-1348-463e-9a28-073e64a84d9e

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP
import Theorems.hex_2f.hex_28.Thm_KSumFreeDilatesSharp_mem_append_iff

open KSumFreeDilatesSharp

theorem solution : ∀ (l1 l2 : List Nat),
    listNodup l1 → listNodup l2 → (∀ x, x ∈ l1 → ¬ (x ∈ l2)) → listNodup (l1 ++ l2)
  | [], l2, _, h2, _ => h2
  | x :: xs, l2, ⟨hx, hxs⟩, h2, hdisj => by
    refine ⟨?_, solution xs l2 hxs h2 (fun y hy => hdisj y (List.Mem.tail _ hy))⟩
    intro hmem
    cases (mem_append_iff x xs l2).mp hmem with
    | inl hl => exact hx hl
    | inr hr => exact hdisj x (List.Mem.head _) hr

-- Prove2me | solution 1 for LogRankBarrierSharp.b3_permComp_mem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:56:05.165663+00:00
-- url     : https://prove2.me/submissions/fff16ba2-70dc-473e-b66f-bfffabd87b68

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution {p q : Nat × Nat × Nat}
    (hp : p ∈ b3Perms) (hq : q ∈ b3Perms) : permComp p q ∈ b3Perms := by
  simp only [b3Perms, List.mem_cons, List.not_mem_nil, or_false] at hp hq ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [permComp, permApply]

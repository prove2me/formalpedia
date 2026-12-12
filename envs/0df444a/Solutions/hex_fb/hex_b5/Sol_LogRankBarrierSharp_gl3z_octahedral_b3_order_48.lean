-- Prove2me | solution 1 for LogRankBarrierSharp.gl3z_octahedral_b3_order_48
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:56:33.345731+00:00
-- url     : https://prove2.me/submissions/ff10da4b-04cf-44e2-b23f-96bbb437aea6

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E
import Theorems.hex_3f.hex_87.Thm_LogRankBarrierSharp_b3_mem_of_parts
import Theorems.hex_e4.hex_ab.Thm_LogRankBarrierSharp_b3_permComp_mem
import Theorems.hex_70.hex_87.Thm_LogRankBarrierSharp_b3_signComp_mem
import Theorems.hex_4b.hex_b2.Thm_LogRankBarrierSharp_signedPermMat3_mul_eq

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution :
    b3Group.length = 48 ∧
    allDistinctBy Mat3Int.eqBool b3Group = true ∧
    b3Group.all (fun M => intEqBool M.det 1 || intEqBool M.det (-1)) = true ∧
    (∀ A B, A ∈ b3Group → B ∈ b3Group → Mat3Int.mul A B ∈ b3Group) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro A B hA hB
  rcases List.mem_flatMap.mp hA with ⟨p, hp, hAs⟩
  rcases List.mem_map.mp hAs with ⟨s, hs, rfl⟩
  rcases List.mem_flatMap.mp hB with ⟨q, hq, hBt⟩
  rcases List.mem_map.mp hBt with ⟨t, ht, rfl⟩
  rw [signedPermMat3_mul_eq p q s t hp hq]
  exact b3_mem_of_parts (b3_permComp_mem hp hq) (b3_signComp_mem hp hs ht)

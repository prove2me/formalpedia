-- Prove2me | solution 2 for GlobalTheory.TypeSum.CasBasis.PB.pairwise_pList
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:35:14.637429+00:00
-- url     : https://prove2.me/submissions/4c7d2613-15bf-4f55-9ec9-ef2820d974d8

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_45.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte
import Theorems.hex_07.hex_14.Thm_GlobalTheory_TypeSum_CasBasis_PB_pList_eq
import Theorems.hex_a9.hex_aa.Thm_P2M_GlobalTheory_TypeSum_CasBasis_PB_mem_pairs__713bc9ace79d
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_TypeSum_CasBasis_PB_nodup_pairs
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_TypeSum_CasBasis_PB_within
import Theorems.hex_6e.hex_bb.Thm_GlobalTheory_TypeSum_CasBasis_PB_across

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.PB
variable {n : ℕ}
namespace GlobalTheory.TypeSum.CasBasis.PB
theorem _root_.solution (ε : Fin n → Bool) : (pList ε).Pairwise fun X Y => B X Y = 0 := by
  rw [pList_eq, List.pairwise_flatMap]
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨a, b⟩ := p
    exact within (mem_pairs' hp)
  · refine (nodup_pairs ε).imp_of_mem fun {p q} hp hq hne => ?_
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    exact across (mem_pairs' hp) (mem_pairs' hq) hne
end GlobalTheory.TypeSum.CasBasis.PB

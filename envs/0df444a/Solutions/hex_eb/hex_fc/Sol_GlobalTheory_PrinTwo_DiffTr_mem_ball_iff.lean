-- Prove2me | solution 1 for GlobalTheory.PrinTwo.DiffTr.mem_ball_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:14:13.859925+00:00
-- url     : https://prove2.me/submissions/1dbb9d80-4cf1-4537-9c2b-e254734c865b

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_87.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpan
import Theorems.hex_c8.hex_5b.Thm_GlobalTheory_PrinTwo_DiffTr_mem_ballSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffTr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.DiffTr
theorem _root_.solution (r : kˣ) (x c : k) :
    x ∈ ball c r ↔ (QuotientAddGroup.mk x : k ⧸ ballSub r) = QuotientAddGroup.mk c := by
  rw [QuotientAddGroup.eq, mem_ballSub]
  show valuation k (x - c) ≤ valuation k (r : k) ↔ valuation k (-x + c) ≤ valuation k (r : k)
  rw [show -x + c = -(x - c) by ring, Valuation.map_neg]
end GlobalTheory.PrinTwo.DiffTr

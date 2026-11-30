-- Prove2me | solution 1 for GlobalTheory.TorsionForm.sgn_erase_of_mem_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:24:16.566636+00:00
-- url     : https://prove2.me/submissions/36234d89-49a7-47ef-ba6f-5f6fb6da4fa9

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Theorems.hex_e6.hex_ea.Thm_GlobalTheory_TorsionForm_sgn_insert_of_notMem_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution {m : ℕ} (i : Fin m) {k : Fin m} {S : Finset (Fin m)} (hk : k ∈ S) :
    sgn i (S.erase k) = sgn i S * (if k < i then -1 else 1) := by
  have h := sgn_insert_of_notMem_ne i (S := S.erase k) (Finset.notMem_erase k S)
  rw [Finset.insert_erase hk] at h
  split_ifs at h ⊢
  · linear_combination h
  · linear_combination -h
end GlobalTheory.TorsionForm

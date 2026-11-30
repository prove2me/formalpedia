-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.sgn_insert_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:42:50.841311+00:00
-- url     : https://prove2.me/submissions/ccfda596-238a-4e90-864a-2119fcb4b7f7

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Theorems.hex_88.hex_58.Thm_GlobalTheory_TorsionForm_FlatAcyc_sgn_erase_of_lt
import Theorems.hex_58.hex_6e.Thm_GlobalTheory_TorsionForm_FlatAcyc_sgn_erase_of_not_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {m : ℕ} {i j : Fin m} {S : Finset (Fin m)} (hi : i ∉ S) :
    sgn j (insert i S) = if i < j then -sgn j S else sgn j S := by
  have e : (insert i S).erase i = S := Finset.erase_insert hi
  split_ifs with h
  · have := sgn_erase_of_lt (Finset.mem_insert_self i S) h (j := j)
    rw [e] at this; rw [this]; ring
  · have := sgn_erase_of_not_lt (S := insert i S) h
    rw [e] at this; rw [this]
end GlobalTheory.TorsionForm.FlatAcyc

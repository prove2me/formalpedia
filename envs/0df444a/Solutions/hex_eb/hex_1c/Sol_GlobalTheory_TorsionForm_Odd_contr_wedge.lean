-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Odd.contr_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:43.650141+00:00
-- url     : https://prove2.me/submissions/0cc67312-7317-4d2b-9edc-9dc6eb11500e

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
import Theorems.hex_e9.hex_43.Thm_GlobalTheory_TorsionForm_Odd_sgn_erase_of_mem
import Theorems.hex_60.hex_d0.Thm_GlobalTheory_TorsionForm_Odd_sgn_insert_of_not_mem
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd
namespace GlobalTheory.TorsionForm.Odd
theorem _root_.solution {m : ℕ} {i k : Fin m} (hik : i ≠ k) (w : Ext m) :
    contr i (wedge k w) = -wedge k (contr i w) := by
  funext S
  simp only [contr, wedge, Pi.neg_apply]
  by_cases hi : i ∈ S <;> by_cases hk : k ∈ S <;>
    simp [hi, hk, hik, Ne.symm hik, Finset.mem_erase, Finset.mem_insert]
  rw [sgn_insert_of_not_mem k hi, sgn_erase_of_mem i hk, Finset.erase_insert_of_ne hik]
  rcases lt_or_gt_of_ne hik with h | h
  · simp [h, not_lt.2 h.le]; ring
  · simp [h, not_lt.2 h.le]; ring
end GlobalTheory.TorsionForm.Odd

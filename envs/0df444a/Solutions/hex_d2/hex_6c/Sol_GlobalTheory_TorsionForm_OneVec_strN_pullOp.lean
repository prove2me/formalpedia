-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.strN_pullOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:03:59.372439+00:00
-- url     : https://prove2.me/submissions/b83d8c65-dae3-4bfc-af6d-71e8c39ffe0f

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Theorems.hex_0e.hex_b2.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_pullOp_single
import Theorems.hex_4c.hex_73.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_pullFull_join

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open GlobalTheory.TorsionForm.OneVec.StrPull
namespace GlobalTheory.TorsionForm.OneVec
theorem _root_.solution {n g : ℕ} (a : Fin n → ℂ) (K : Ext (n + n + g) →L[ℂ] Ext (n + n + g)) :
    strN (pullOp a K) = pullBaseL a (strN K) := by
  have h : strN K = ∑ I : Finset (Fin g), ((-1) ^ I.card * (I.card : ℂ)) •
      (fun S' : Finset (Fin (n + n)) => K (Pi.single (join ∅ I) 1) (join S' I)) := by
    funext S'
    simp [strN, Finset.sum_apply, smul_eq_mul]
  rw [h, map_sum]
  funext S
  rw [Finset.sum_apply]
  simp only [strN, pullOp_single, pullFull_join, map_smul, Pi.smul_apply, smul_eq_mul]
  rfl
end GlobalTheory.TorsionForm.OneVec

-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.sgn_erase_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:37.837014+00:00
-- url     : https://prove2.me/submissions/4803470f-9a43-45ce-9058-3eda4706f374

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.ExtFunctor
theorem _root_.solution {k l : Fin m} {S : Finset (Fin m)} (hk : k ∈ S) (h : k < l) :
    sgn l (S.erase k) = - sgn l S := by
  unfold sgn
  rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp [hk, h])]
  have : 0 < (S.filter (· < l)).card := Finset.card_pos.2 ⟨k, by simp [hk, h]⟩
  obtain ⟨n, hn⟩ : ∃ n, (S.filter (· < l)).card = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
  rw [hn]; simp [pow_succ]
end GlobalTheory.ExtFunctor

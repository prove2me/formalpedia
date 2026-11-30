-- Prove2me | solution 1 for ThreeSum.WeightedPhysicalEuler.rowKey_precedes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:12:27.714198+00:00
-- url     : https://prove2.me/submissions/08754e80-749a-4e05-a94e-33096ecb8ceb

import Definitions.hex_a8.hex_80.Def_Submission_Weighted_EulerMetadata
import Definitions.hex_a3.hex_8b.Def_Submission_ThreeSum_LightTernaryEulerMemo
import Definitions.hex_9e.hex_cd.Def_Submission_ThreeSum_TernaryPartialEuler
import Definitions.hex_4c.hex_b9.Def_Submission_Weighted_PhysicalEuler
import Theorems.hex_f1.hex_1b.Thm_ThreeSum_WeightedPhysicalEuler_ordinal_spec
import Theorems.hex_e7.hex_96.Thm_ThreeSum_WeightedPhysicalEuler_rowKey_zero
import Theorems.hex_7a.hex_3d.Thm_ThreeSum_WeightedPhysicalEuler_rowKey_bank
import Theorems.hex_42.hex_0a.Thm_ThreeSum_WeightedPhysicalEuler_rowKey_near
import Theorems.hex_80.hex_eb.Thm_ThreeSum_WeightedPhysicalEuler_near_predecessor_present
import Theorems.hex_32.hex_ac.Thm_ThreeSum_TernaryEuler_predecessor_rank_lt
import Theorems.hex_3b.hex_97.Thm_WeightedCache_predecessor_rank_lt


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedPhysicalEuler
open Finset ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.TernaryCodeSemantics
open ThreeSum.WeightedBankEnumeration (cacheCost)
set_option maxHeartbeats 3000000
namespace ThreeSum.WeightedPhysicalEuler
theorem _root_.solution {N nb nn T bv nv : ℕ} (Q R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (hsep : bv+nb≤nv) (hnb : 0<nb)
    (hbank : ∀ W, cacheCost W≤T → ∃ j<nb, bankWords j=W)
    (hnear : ∀ W, Below W Q → T<cacheCost W → ∃ j<nn, nearWords j=W)
    (hRQ : Below R Q) (i : Fin N) :
    rowKey R bankWords nearWords nb nn T bv nv i.val<nv ∨
      ∃ j<nn, rowKey R bankWords nearWords nb nn T bv nv i.val=nv+j ∧
        rank (nearWords j)<rank R := by
  by_cases hz : (R i).val=0
  · rw [rowKey_zero R bankWords nearWords i hz]
    exact Or.inl (by omega)
  · have hp : 0<(R i).val := by omega
    by_cases hr : cacheCost (predecessor R i)≤T
    · rw [rowKey_bank R bankWords nearWords i hp hr]
      have hh := (ordinal_spec (hbank _ hr)).1
      exact Or.inl (by omega)
    · have hh := ordinal_spec (near_predecessor_present Q R nearWords hnear hRQ i (by omega))
      refine Or.inr ⟨_,hh.1,rowKey_near R bankWords nearWords i hp (by omega),?_⟩
      rw [hh.2]
      exact predecessor_rank_lt R i hp
end ThreeSum.WeightedPhysicalEuler

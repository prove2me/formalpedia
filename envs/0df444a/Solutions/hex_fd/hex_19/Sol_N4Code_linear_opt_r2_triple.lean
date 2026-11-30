-- Prove2me | solution 1 for N4Code.linear_opt_r2_triple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:51:51.678332+00:00
-- url     : https://prove2.me/submissions/9d464653-762f-4f1a-8fbf-95b88165051c

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d5.hex_58.Thm_N4Code_universalStrictBetter_of_equiv_left
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left
import Theorems.hex_a1.hex_1f.Thm_N4Code_universalStrictBetter_trans
import Theorems.hex_2d.hex_a7.Thm_N4Code_linear_descent_step_r2
import Theorems.hex_33.hex_a8.Thm_N4Code_linCode_sorted_equiv
import Theorems.hex_5d.hex_5f.Thm_N4Code_r2_base_counts
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k n : ℕ} (hk : 1 ≤ k) (hn : n = k + k + (k - 1)) :
    ∀ a b c : ℕ, ∀ hsum : a + b + c = n,
      ¬ Equivalent (linCode k k (k - 1) (by omega)) (linCode a b c hsum) →
        UniversalStrictBetter (linCode k k (k - 1) (by omega)) (linCode a b c hsum) := by
  let I : Code n := linCode k k (k - 1) (by omega)
  have hmain : ∀ s : ℕ, ∀ a b c : ℕ, ∀ hsum : a + b + c = n,
      max a (max b c) - min a (min b c) = s →
        ¬ Equivalent I (linCode a b c hsum) → UniversalStrictBetter I (linCode a b c hsum) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b c hsum hspread hne
      rcases linCode_sorted_equiv hsum with ⟨A, B, C, hsumABC, hord, hEqABC, hEq, hspEq⟩
      have hspABC : max A (max B C) - min A (min B C) = s := by
        rw [hspEq]
        exact hspread
      have hAC : A - C = s := by
        have hCA : C ≤ A := by omega
        have hred : max A (max B C) - min A (min B C) = A - C := by
          simp [hord, hEqABC, hCA]
        rw [← hred]
        exact hspABC
      by_cases hbase : A - C ≤ 1
      · -- base: (A,B,C) = (k,k,k−1), equivalent to the ideal
        exfalso
        have hcnts : A = k ∧ B = k ∧ C = k - 1 := r2_base_counts hk ⟨hord, hEqABC⟩ (by omega) hbase
        rcases hcnts with ⟨hA, hB, hC⟩
        subst A
        subst B
        subst C
        have hEqI : Equivalent (linCode k k (k - 1) hsumABC) I := by
          simpa [I] using (equivalent_refl (linCode k k (k - 1) hsumABC))
        have hEq : Equivalent I (linCode a b c hsum) :=
          equivalent_trans (equivalent_symm hEqI) (equivalent_symm hEq)
        exact hne hEq
      · -- descent: strictly better code with smaller spread
        have hsp2 : 2 ≤ A - C := by omega
        rcases linear_descent_step_r2 hk hn ⟨hord, hEqABC⟩ hsumABC hsp2 with ⟨a', c', hsum', hspdec, hbetter⟩
        have hsp' : max a' (max B c') - min a' (min B c') < s := by omega
        have hIH := ih (max a' (max B c') - min a' (min B c')) hsp' a' B c' hsum' rfl
        have hIgtDs : UniversalStrictBetter I (linCode A B C hsumABC) := by
          by_cases hEq' : Equivalent I (linCode a' B c' hsum')
          · exact universalStrictBetter_of_equiv_left (equivalent_symm hEq') hbetter
          · exact universalStrictBetter_trans (hIH hEq') hbetter
        exact universalStrictBetter_of_eq_left hIgtDs
          (universalEqual_of_equivalent (linCode a b c hsum) (linCode A B C hsumABC) hEq)
  intro a b c hsum hne
  have hm := hmain (max a (max b c) - min a (min b c)) a b c hsum rfl hne
  simpa [I] using hm
end N4Code

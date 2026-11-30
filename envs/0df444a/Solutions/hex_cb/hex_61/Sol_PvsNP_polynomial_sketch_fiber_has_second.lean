-- Prove2me | solution 1 for PvsNP.polynomial_sketch_fiber_has_second
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:25:46.574273+00:00
-- url     : https://prove2.me/submissions/6d38eb53-e1b0-497d-b732-ae22a1a12e33

import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

open MvPolynomial

theorem solution {K Variable Check : Type}
    [Fintype K] [Field K] [DecidableEq K]
    [Fintype Variable] [DecidableEq Variable] [Fintype Check]
    (p : ℕ) [CharP K p] (characteristic : 1 < p)
    (f : Check → MvPolynomial Variable K) (base : Variable → K)
    (small : (∑ j, (f j).totalDegree) < Fintype.card Variable) :
    ∃ other : Variable → K, other ≠ base ∧ ∀ j, eval other (f j) = eval base (f j) := by
  classical
  let shifted (j : Check) := f j - C (eval base (f j))
  have degree : (∑ j, (shifted j).totalDegree) < Fintype.card Variable :=
    (Finset.sum_le_sum (fun j _ => totalDegree_sub_C_le (f j) (eval base (f j)))).trans_lt small
  let Fiber := { other : Variable → K // ∀ j, eval other (f j) = eval base (f j) }
  have divides : p ∣ Fintype.card Fiber := by
    simpa only [Fiber, shifted, eval_sub, eval_C, sub_eq_zero] using
      (char_dvd_card_solutions_of_fintype_sum_lt p (f := shifted) degree)
  let point : Fiber := ⟨base, fun _ => rfl⟩
  have nonzero : 0 < Fintype.card Fiber := Fintype.card_pos_iff.mpr ⟨point⟩
  have large : 1 < Fintype.card Fiber := characteristic.trans_le (Nat.le_of_dvd nonzero divides)
  obtain ⟨other, differs⟩ := Fintype.exists_ne_of_one_lt_card large point
  exact ⟨other.val, fun equal => differs (Subtype.ext equal), other.property⟩

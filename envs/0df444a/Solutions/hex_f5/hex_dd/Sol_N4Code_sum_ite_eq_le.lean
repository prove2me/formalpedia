-- Prove2me | solution 1 for N4Code.sum_ite_eq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:02.245738+00:00
-- url     : https://prove2.me/submissions/76fe56d5-9450-4639-9abe-5f837f6cdba0

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {d B X : ℕ} (hX : 1 ≤ X) :
    (∑ i ∈ Finset.Icc 1 d, if X = i then B else 0) = if X ≤ d then B else 0 := by
  by_cases hXd : X ≤ d
  · rw [if_pos hXd]
    have hmem : X ∈ Finset.Icc 1 d := by
      simp [Finset.mem_Icc, hX, hXd]
    calc
      (∑ i ∈ Finset.Icc 1 d, if X = i then B else 0) = if X = X then B else 0 :=
        Finset.sum_eq_single X (by intro i hi hne; rw [if_neg (by intro h; exact hne h.symm)])
          (by intro hne; exact False.elim (hne hmem))
      _ = B := by simp
  · rw [if_neg hXd]
    apply Finset.sum_eq_zero
    intro i hi
    have hle : i ≤ d := (Finset.mem_Icc.mp hi).2
    have hne : X ≠ i := by
      intro heq
      rw [heq] at hXd
      exact hXd hle
    rw [if_neg hne]
end N4Code

-- Prove2me | solution 1 for BudgetWelfare.proposition_8_decomposable_pub
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:47:00.022877+00:00
-- url     : https://prove2.me/submissions/0f956613-228c-43eb-b444-bb29ecde2179

import Mathlib
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable
import Definitions.hex_38.hex_cc.Def_BudgetWelfare_PropUpperBounds

namespace BudgetWelfare.P8

theorem pub_of_contribution {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) (c : Fin n → Fin m → ℝ)
    (hc : IsContribution P a c) : PropUpperBoundsAt P a := by
  obtain ⟨h1, -, h3, h4⟩ := hc
  intro j
  have hle : ∀ i, c i j ≤ if a j ≤ vote P i j then 1 / (n : ℝ) else 0 := by
    intro i
    split_ifs with h
    · exact (h1 i j).2
    · rcases (h1 i j).1.lt_or_eq with hlt | heq
      · exact absurd (h4 i j hlt) h
      · exact heq.symm.le
  calc a j = ∑ i, c i j := (h3 j).symm
    _ ≤ ∑ i, (if a j ≤ vote P i j then 1 / (n : ℝ) else 0) :=
        Finset.sum_le_sum (fun i _ => hle i)
    _ = ((Finset.univ.filter (fun i => a j ≤ vote P i j)).card : ℝ) / n := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

end BudgetWelfare.P8

open BudgetWelfare in
theorem solution (A : Mechanism) (hdec : Decomposable A) :
    PropUpperBounds A := by
  intro n m hn hm P
  obtain ⟨c, hc⟩ := hdec n m hn hm P
  exact P8.pub_of_contribution P (A P) c hc

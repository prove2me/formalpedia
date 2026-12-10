-- Prove2me | solution 1 for SinkhornTropicalCore.exists_max_fin_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:07:22.992919+00:00
-- url     : https://prove2.me/submissions/54851e5b-9280-433c-9c44-1231523b5811

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution {n : Nat} (d : Fin n → Int) :
    ∀ (k : Nat), k < n → ∃ i : Fin n, i.val ≤ k ∧ ∀ j : Fin n, j.val ≤ k → d j ≤ d i
  | 0, hk => by
    refine ⟨⟨0, hk⟩, Nat.le_refl 0, ?_⟩
    intro j hj
    have hjeq : j = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    rw [hjeq]
    exact Int.le_refl _
  | k + 1, hk => by
    have hk' : k < n := Nat.lt_of_succ_lt hk
    obtain ⟨m, hmle, hmmax⟩ := solution d k hk'
    let nxt : Fin n := ⟨k + 1, hk⟩
    rcases Int.le_total (d m) (d nxt) with hle | hle
    · refine ⟨nxt, Nat.le_refl (k + 1), ?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact Int.le_trans (hmmax j (Nat.le_of_lt_succ hlt)) hle
      · have hjeq : j = nxt := Fin.ext heq
        rw [hjeq]
        exact Int.le_refl _
    · refine ⟨m, Nat.le_trans hmle (Nat.le_succ k), ?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact hmmax j (Nat.le_of_lt_succ hlt)
      · have hjeq : j = nxt := Fin.ext heq
        rw [hjeq]
        exact hle

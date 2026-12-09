-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.canonical_rank_cover
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:04:18.229949+00:00
-- url     : https://prove2.me/submissions/5b98abf8-2bf9-4162-abca-117454f60863

import Definitions.hex_2f.hex_3b.Def_DynApproxIdx_Main_RangeTreeRAM

open DynApproxIdx.Main.RangeTree

theorem solution :
    ∀ fuel l lo hi : ℕ, hi < 2 ^ fuel →
    (cover fuel l lo hi).length ≤ 2 * fuel ∧
    ∀ rank : ℕ, (cover fuel l lo hi).countP (containsRank rank) =
      if lo ≤ rank / 2^l ∧ rank / 2^l < hi then 1 else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro l lo hi h
    have hz : hi = 0 := by simpa using h
    simp [cover, hz]
  | succ f ih =>
    intro l lo hi h
    by_cases nonempty : lo < hi
    · have h' : hi / 2 < 2^f := by rw [pow_succ] at h; omega
      obtain ⟨hl, hm⟩ := ih (l + 1) ((lo + 1) / 2) (hi / 2) h'
      constructor
      · simp only [cover, if_pos nonempty, List.length_append]
        split <;> split <;> simp only [List.length_cons, List.length_nil] <;> omega
      · intro rank
        have hd : rank / 2^(l+1) = rank / 2^l / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
        simp only [cover, if_pos nonempty, List.countP_append, hm, hd]
        split <;> split <;> simp [List.countP_cons, containsRank] <;>
          split_ifs <;> omega
    · simp [cover, nonempty]
      intro rank hlo
      omega

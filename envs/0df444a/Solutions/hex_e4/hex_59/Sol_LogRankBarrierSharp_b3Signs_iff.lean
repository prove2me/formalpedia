-- Prove2me | solution 1 for LogRankBarrierSharp.b3Signs_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:55:32.019522+00:00
-- url     : https://prove2.me/submissions/a9fccb88-b495-4cb6-a0a2-aa6aefb479e3

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (s : Int × Int × Int) :
    s ∈ b3Signs ↔ (s.1 = 1 ∨ s.1 = -1) ∧ (s.2.1 = 1 ∨ s.2.1 = -1) ∧ (s.2.2 = 1 ∨ s.2.2 = -1) := by
  rcases s with ⟨a, b, c⟩
  constructor
  · intro h
    simp only [b3Signs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;> cases h <;>
      exact ⟨by first | exact Or.inl rfl | exact Or.inr rfl,
             by first | exact Or.inl rfl | exact Or.inr rfl,
             by first | exact Or.inl rfl | exact Or.inr rfl⟩
  · rintro ⟨ha, hb, hc⟩
    simp only [b3Signs, List.mem_cons, List.not_mem_nil, or_false]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

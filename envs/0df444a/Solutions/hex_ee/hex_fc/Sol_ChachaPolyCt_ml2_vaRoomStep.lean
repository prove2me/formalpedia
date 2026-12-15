-- Prove2me | solution 1 for ChachaPolyCt.ml2_vaRoomStep
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T23:01:21.799587+00:00
-- url     : https://prove2.me/submissions/4a6430ba-d150-4442-8b82-408bb6b30014

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
section
section
/-!
# q812 level 2: `ml2_vaRoomGap` and `ml2_vaRoomStep`

`vaRoomStep`: the new ranges are appended to the intervals. `vaRoomGap`: a first-fit pigeonhole on
intervals: try the lowest candidate base; if an interval meets it, move past that interval (to the
next page boundary) and drop it.
-/

open ChachaPolyCt Arm64

set_option linter.unusedVariables false

namespace Q812L2P

/-! ## Lists of intervals -/

theorem sum_snd_le (B : Nat) : ∀ (l : List (BitVec 64 × Nat)), (∀ iv ∈ l, iv.2 ≤ B) →
    (l.map Prod.snd).sum ≤ l.length * B
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sum_snd_le B l (fun iv hiv => h iv (List.mem_cons_of_mem _ hiv))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-! ## First fit -/

/-! ## `canMap` from per-byte unmappedness -/

end Q812L2P

open Q812L2P

/-! ## The two statements -/

theorem ChachaPolyCt.ml2_vaRoomStep_dev :
    ∀ (m₀ m : Arm64.Memory) (k j B : Nat), VaRoom m₀ (k + j) B → MapGrowth m₀ m j B →
      VaRoom m k B := by
  intro m₀ m k j B hv hg
  obtain ⟨I, T, ⟨ivs, hl, hsum, hcov⟩, hb⟩ := hv
  obtain ⟨nivs, nl, nB, ncov⟩ := hg
  have hns := sum_snd_le B nivs nB
  have hjB : nivs.length * B ≤ j * B := Nat.mul_le_mul_right B nl
  refine ⟨I + j, T + j * B,
    ⟨ivs ++ nivs.map (fun iv => (iv.1.toNat, iv.2)), ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · simp only [List.map_append, List.sum_append, List.map_map]
    have : (nivs.map (Prod.snd ∘ fun iv : BitVec 64 × Nat => (iv.1.toNat, iv.2))).sum =
        (nivs.map Prod.snd).sum := by
      congr 1
    omega
  · intro a ha hp
    rcases ncov a hp with h | ⟨iv, hiv, h1, h2⟩
    · obtain ⟨iv, hiv, h⟩ := hcov a ha h
      exact ⟨iv, List.mem_append_left _ hiv, h⟩
    · exact ⟨(iv.1.toNat, iv.2), List.mem_append_right _ (List.mem_map_of_mem hiv), h1, h2⟩
  · have e : 2 ^ 16 + (T + j * B) + k * B + (I + j + k + 1) * (B + 8192) =
        2 ^ 16 + T + (k + j) * B + (I + (k + j) + 1) * (B + 8192) := by
      simp only [Nat.add_mul, Nat.one_mul]; omega
    omega

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ (m₀ m : Arm64.Memory) (k j B : Nat), VaRoom m₀ (k + j) B → MapGrowth m₀ m j B →
      VaRoom m k B := by
  apply ChachaPolyCt.ml2_vaRoomStep_dev <;> assumption

end

-- Prove2me | solution 1 for Waring.G_one
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T02:51:18.591473+00:00
-- url     : https://prove2.me/submissions/3f06a9ea-1763-4240-8333-f8e6292f5277

import Mathlib
import Definitions.hex_1b.hex_59.Def_Waring_Defs
set_option autoImplicit false

theorem solution : Waring.G 1 = 1 := by
  have key : Waring.WaringProperty 1 1 := by
    refine ⟨1, fun n hn => ?_⟩
    exact ⟨fun _ => n, fun _ => Nat.lt_of_lt_of_le Nat.zero_lt_one hn, by simp⟩
  unfold Waring.G
  apply le_antisymm
  · exact Nat.sInf_le key
  · have hmem := Nat.sInf_mem (⟨1, key⟩ : {s : ℕ | Waring.WaringProperty 1 s}.Nonempty)
    by_contra hlt
    have h0 : sInf {s : ℕ | Waring.WaringProperty 1 s} = 0 := by omega
    rw [h0] at hmem
    obtain ⟨N, hN⟩ := hmem
    obtain ⟨a, _, ha⟩ := hN (N + 1) (by omega)
    simp at ha

-- Prove2me | solution 1 for seed_bb1_encoding_legendre_bounded_nonhalt
-- status  : ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T02:40:28.412422+00:00
-- url     : https://prove2.me/submissions/2b993380-9718-42f4-89bf-83283dc9ac89

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core

namespace SeedBB1

theorem initial_ahead (M : Machine) : ahead M initial := by
  exact ⟨rfl, fun _ _ => rfl⟩

end SeedBB1

namespace SeedBB1

theorem step_ahead (M : Machine) (h : M.onZero.stop = false)
    (c : Config) (hc : ahead M c) : ahead M (step M c) := by
  rcases hc with ⟨hh, hb⟩
  have hz : c.tape c.head = false := by
    apply hb
    split <;> omega
  simp only [step, hh, Bool.false_eq_true, if_false, hz]
  refine ⟨h, ?_⟩
  intro i hi
  by_cases hd : M.onZero.right = true
  · simp [hd] at hi
    have hne : i ≠ c.head := by omega
    simp only [hne, if_false]
    apply hb
    simp [hd]
    omega
  · have hf : M.onZero.right = false := by
      cases he : M.onZero.right <;> simp_all
    simp [hf] at hi
    have hne : i ≠ c.head := by omega
    simp only [hne, if_false]
    apply hb
    simp [hf]
    omega

end SeedBB1

namespace SeedBB1

theorem run_ahead (M : Machine) (h : M.onZero.stop = false)
    (k : Nat) : ahead M (run M k) := by
  induction k with
  | zero => exact initial_ahead M
  | succ k ih => exact step_ahead M h _ ih

end SeedBB1

namespace SeedBB1

theorem accepts_correct (M : Machine) :
    accepts M = true ↔ ∃ k : Nat, (run M k).halted = true := by
  constructor
  · intro h
    exact ⟨1, by simpa [run, step, initial, accepts] using h⟩
  · rintro ⟨k, hk⟩
    cases h : M.onZero.stop with
    | false =>
      have hh := (run_ahead M h k).1
      rw [hh] at hk
      contradiction
    | true => exact h

end SeedBB1

namespace SeedBB1

theorem encode_correct (b : Bool) : accepts (encode b) = b := rfl

end SeedBB1

namespace SeedBB1Progress

theorem legendre_bounded (n : Nat) (hn : 1 ≤ n) (hmax : n ≤ 25) :
    legendreBit n = true := by
  unfold legendreBit
  apply decide_eq_true
  interval_cases n
  · exact ⟨⟨2, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨5, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨11, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨17, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨29, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨37, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨53, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨67, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨83, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨101, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨127, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨149, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨173, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨197, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨227, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨257, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨293, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨331, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨367, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨401, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨443, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨487, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨541, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨577, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨631, by norm_num⟩, by norm_num, by norm_num⟩

end SeedBB1Progress

namespace SeedBB1Encoding

theorem stops_iff (b : Bool) : Stops b ↔ b = true := by
  unfold Stops
  rw [← SeedBB1.accepts_correct, SeedBB1.encode_correct]

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem nonstops_iff (b : Bool) : (¬ Stops (!b)) ↔ b = true := by
  rw [stops_iff]
  cases b <;> decide

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem legendre_bounded_nonhalt (n : Nat) (hn : 1 ≤ n) (hb : n ≤ 25) :
    ¬ ∃ t : Nat, (SeedBB1.run (legendreMachine n) t).halted = true := by
  change ¬ Stops (!SeedBB1Progress.legendreBit n)
  exact (nonstops_iff _).mpr (SeedBB1Progress.legendre_bounded n hn hb)

end SeedBB1Encoding

open SeedBB1Encoding

theorem solution (n : Nat) (hn : 1 ≤ n) (hb : n ≤ 25) :
    ¬ ∃ t : Nat, (SeedBB1.run (legendreMachine n) t).halted = true := by
  exact SeedBB1Encoding.legendre_bounded_nonhalt n hn hb

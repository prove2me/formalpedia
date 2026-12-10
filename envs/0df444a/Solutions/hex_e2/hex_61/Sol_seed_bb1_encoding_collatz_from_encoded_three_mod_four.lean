-- Prove2me | solution 1 for seed_bb1_encoding_collatz_from_encoded_three_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T02:44:19.990689+00:00
-- url     : https://prove2.me/submissions/dac2cece-bdec-49a7-8a1f-d596825c1f9c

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

theorem four_one (k : Nat) :
    (step^[3]) (4*k+1) = 3*k+1 := by
  have hodd : ¬ Even (4*k+1) := by
    rintro ⟨a, ha⟩
    omega
  have he1 : Even (12*k+4) := ⟨6*k+2, by omega⟩
  have he2 : Even (6*k+2) := ⟨3*k+1, by omega⟩
  have h1 : step (4*k+1) = 12*k+4 := by
    simp only [step, if_neg hodd]
    omega
  have h2 : step (12*k+4) = 6*k+2 := by
    simp only [step, if_pos he1]
    omega
  have h3 : step (6*k+2) = 3*k+1 := by
    simp only [step, if_pos he2]
    omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, h1, h2, h3]

end SeedBB1Progress

namespace SeedBB1Progress

theorem collatz_from_three_mod_four
    (h3 : ∀ k : Nat, ∃ t : Nat, (step^[t]) (4*k+3) = 1) :
    ∀ n : Nat, 0 < n → ∃ t : Nat, (step^[t]) n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst n
      exact ⟨0, rfl⟩
    by_cases he : n % 2 = 0
    · have hev : Even n := ⟨n/2, by omega⟩
      have hs : step n = n/2 := by simp [step, hev]
      obtain ⟨t, ht⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨t+1, by simpa only [Function.iterate_succ_apply, hs] using ht⟩
    · by_cases hm : n % 4 = 1
      · have e : n = 4*(n/4)+1 := by omega
        have hs : (step^[3]) n = 3*(n/4)+1 := by
          calc
            (step^[3]) n = (step^[3]) (4*(n/4)+1) := congrArg (step^[3]) e
            _ = 3*(n/4)+1 := four_one _
        obtain ⟨t, ht⟩ := ih (3*(n/4)+1) (by omega) (by omega)
        exact ⟨t+3, by simpa only [Function.iterate_add_apply, hs] using ht⟩
      · have e : n = 4*(n/4)+3 := by omega
        obtain ⟨t, ht⟩ := h3 (n/4)
        exact ⟨t, by simpa only [← e] using ht⟩

end SeedBB1Progress

namespace SeedBB1Encoding

theorem stops_iff (b : Bool) : Stops b ↔ b = true := by
  unfold Stops
  rw [← SeedBB1.accepts_correct, SeedBB1.encode_correct]

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem collatz_point (n t : Nat) :
    Stops (collatzBit n t) ↔ (SeedBB1Progress.step^[t]) n = 1 := by
  rw [stops_iff, collatzBit, decide_eq_true_eq]

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem collatz_all_iff :
    (∀ n : Nat, 0 < n → ∃ t : Nat, Stops (collatzBit n t)) ↔
    (∀ n : Nat, 0 < n → ∃ t : Nat, (SeedBB1Progress.step^[t]) n = 1) := by
  simp only [collatz_point]

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem collatz_from_encoded_three_mod_four
    (h : ∀ k : Nat, ∃ t : Nat, Stops (collatzBit (4*k+3) t)) :
    ∀ n : Nat, 0 < n → ∃ t : Nat, Stops (collatzBit n t) := by
  apply collatz_all_iff.mpr
  apply SeedBB1Progress.collatz_from_three_mod_four
  simpa only [collatz_point] using h

end SeedBB1Encoding

open SeedBB1Encoding

theorem solution
    (h : ∀ k : Nat, ∃ t : Nat, Stops (collatzBit (4*k+3) t)) :
    ∀ n : Nat, 0 < n → ∃ t : Nat, Stops (collatzBit n t) := by
  exact SeedBB1Encoding.collatz_from_encoded_three_mod_four h

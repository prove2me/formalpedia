-- Prove2me | solution 1 for ElliottHalberstam.sum_E_Icc_ge
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:26:26.570986+00:00
-- url     : https://prove2.me/submissions/5927340a-d52c-4ff7-b543-6a916d1a0dbf

import Mathlib
import Definitions.hex_c9.hex_52.Def_EH_Endpoint
import Theorems.hex_45.hex_6b.Thm_ElliottHalberstam_half_le_E

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

end ElliottHalberstam
end

open Finset Real
open ElliottHalberstam
theorem solution {x : ℕ} (hx : 2 ≤ x) :
    (Nat.primeCounting x : ℝ) / 4 - 1 ≤ ∑ q ∈ Icc 1 x, E x q := by
  set S : Finset ℕ := Nat.primesLE x \ Nat.primesLE (Nat.primeCounting x + 1) with hS
  have hmem : ∀ q ∈ S, q.Prime ∧ q ≤ x ∧ Nat.primeCounting x + 1 < q := by
    intro q hq
    simp only [hS, mem_sdiff, Nat.mem_primesLE] at hq
    exact ⟨hq.1.2, hq.1.1, by by_contra hc; exact hq.2 ⟨by omega, hq.1.2⟩⟩
  have hsub : S ⊆ Icc 1 x := fun q hq ↦
    mem_Icc.2 ⟨(hmem q hq).1.one_lt.le, (hmem q hq).2.1⟩
  have hcard : Nat.primeCounting x - (Nat.primeCounting x / 2 + 2) ≤ #S := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
    rcases Nat.eq_zero_or_pos (Nat.primeCounting x) with h0 | hpos
    · omega
    have h := Nat.primeCounting'_add_le (a := 2) (k := 3) (by norm_num) (by norm_num)
      (Nat.primeCounting x - 1)
    have h3 : Nat.primeCounting' 3 = 1 := by decide
    have ht : Nat.totient 2 = 1 := by decide
    have e : Nat.primeCounting (Nat.primeCounting x + 1)
        = Nat.primeCounting' (3 + (Nat.primeCounting x - 1)) := by
      rw [Nat.primeCounting]; congr 1; omega
    rw [h3, ht, ← e] at h
    omega
  have hcardR : (Nat.primeCounting x : ℝ) / 2 - 2 ≤ #S := by
    have : (Nat.primeCounting x : ℝ) ≤ #S + ((Nat.primeCounting x / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : Nat.primeCounting x ≤ #S + Nat.primeCounting x / 2 + 2)
    have h2 : ((Nat.primeCounting x / 2 : ℕ) : ℝ) ≤ (Nat.primeCounting x : ℝ) / 2 :=
      Nat.cast_div_le
    linarith
  calc (Nat.primeCounting x : ℝ) / 4 - 1 ≤ ∑ _q ∈ S, (1 / 2 : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; linarith
    _ ≤ ∑ q ∈ S, E x q :=
        sum_le_sum fun q hq ↦ half_le_E (hmem q hq).1 hx (hmem q hq).2.2
    _ ≤ ∑ q ∈ Icc 1 x, E x q :=
        sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ E_nonneg x q

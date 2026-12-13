-- Prove2me | solution 1 for ElliottHalberstam.card_class_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:02.777895+00:00
-- url     : https://prove2.me/submissions/5d249721-6f01-4c21-b622-552230b42596

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution (n : ℕ) {q : ℕ} (a : ZMod q) :
    #{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} ≤ n / q + 1 := by
  have hinj : Set.InjOn (fun m ↦ m / q) ({m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : Finset ℕ) := by
    intro m hm m' hm' h
    rw [mem_coe, mem_filter] at hm hm'
    have hmod : m % q = m' % q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hm.2.trans hm'.2.symm)
    simp only at h
    rw [← Nat.div_add_mod m q, ← Nat.div_add_mod m' q, h, hmod]
  have hmaps : ∀ m ∈ ({m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : Finset ℕ),
      m / q ∈ range (n / q + 1) := by
    intro m hm
    rw [mem_filter, mem_Ioc] at hm
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2))
  simpa using card_le_card_of_injOn _ hmaps hinj

-- Prove2me | solution 1 for Sublemma.NumberTheory.card_bad_le
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T18:06:13.485677+00:00
-- url     : https://prove2.me/submissions/a356909c-c699-4dd9-9865-480ebab8f201

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Interval
import Definitions.hex_8d.hex_96.Def_Sublemma_NumberTheory_IsSmooth

open Sublemma.NumberTheory

open scoped Classical in
theorem solution {α : Type*} (s : Finset α) (f : α → ℕ) (y : ℝ) {N : ℕ}
    (hf : ∀ x ∈ s, f x ≤ N) :
    (s.filter fun x => ¬ IsSmooth y (f x)).card ≤
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime, (s.filter fun x => p ∣ f x).card := by
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro x hx
  obtain ⟨hxs, hbad⟩ := Finset.mem_filter.mp hx
  simp only [IsSmooth, not_forall, not_le] at hbad
  obtain ⟨p, hp, hyp⟩ := hbad
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hmem := Finset.mem_Ioc.mpr
    ⟨(Nat.floor_lt' hprime.ne_zero).mpr hyp, (Nat.le_of_mem_primeFactors hp).trans (hf x hxs)⟩
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hmem, hprime⟩, Finset.mem_filter.mpr ⟨hxs, Nat.dvd_of_mem_primeFactors hp⟩⟩

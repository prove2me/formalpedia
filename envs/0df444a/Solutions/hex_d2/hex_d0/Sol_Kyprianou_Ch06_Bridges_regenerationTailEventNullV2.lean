-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.regenerationTailEventNullV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:46:59.249647+00:00
-- url     : https://prove2.me/submissions/824cb22b-60ee-4918-a11b-270c0d3f3a27

import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- Repeated regeneration with a fixed positive success probability rules out
a persistent event on which the regenerated successes eventually disappear. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (A B : Nat → Set Omega) (q : ENNReal) (hq : q ≠ 0)
    (hTail : ∀ n : Nat, NullMeasurableSet
      (⋃ k : {k : Nat // n ≤ k}, B k.1) P)
    (hRatio : ∀ n, P (B n) = q * P (A n))
    (hEventually : ∀ᵐ w ∂P, ∃ N : Nat, ∀ n ≥ N, w ∉ B n) :
    P (⋂ n, A n) = 0 := by
  let U (n : Nat) := ⋃ k : {k : Nat // n ≤ k}, B k.1
  have ha : Antitone U := by
    intro n m hnm w hw
    obtain ⟨k, hk⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨⟨k.1, hnm.trans k.2⟩, hk⟩
  have hz : P (⋂ n, U n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hEventually)
    intro w hw h
    obtain ⟨N, hN⟩ := h
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hw N)
    exact hN k.1 k.2 hk
  have hi := ha.measure_iInter hTail ⟨0, measure_ne_top P (U 0)⟩
  have hb : q * P (⋂ n, A n) ≤ ⨅ n, P (U n) := by
    apply le_iInf
    intro n
    calc
      q * P (⋂ k, A k) ≤ q * P (A n) :=
        by
          have hh : P (⋂ k, A k) ≤ P (A n) := measure_mono (iInter_subset A n)
          exact mul_le_mul_right hh q
      _ = P (B n) := (hRatio n).symm
      _ ≤ P (U n) := measure_mono (fun w hw =>
        mem_iUnion.mpr ⟨⟨n, le_rfl⟩, hw⟩)
  rw [← hi, hz] at hb
  exact (mul_eq_zero.mp (le_antisymm hb bot_le)).resolve_left hq

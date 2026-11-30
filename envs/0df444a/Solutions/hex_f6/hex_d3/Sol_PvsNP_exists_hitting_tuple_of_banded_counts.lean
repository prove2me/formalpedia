-- Prove2me | solution 1 for PvsNP.exists_hitting_tuple_of_banded_counts
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:02:00.000913+00:00
-- url     : https://prove2.me/submissions/dd5a115b-e93c-46a5-a5c5-bec3543c0d4f

import Mathlib

set_option autoImplicit false

namespace BandedHittingProof

/-- A fixed tuple of test points hits every difference when the sum of their
miss-tuple counts is smaller than the total number of tuples. -/
theorem exists_hitting_tuple_of_miss_sum_lt {Word Mask : Type*}
    [Fintype Word] [Fintype Mask] [DecidableEq Mask]
    (miss : Word → Finset Mask) (k : ℕ)
    (small : (∑ w : Word, (miss w).card ^ k) < Fintype.card Mask ^ k) :
    ∃ points : Fin k → Mask, ∀ w, ∃ i, points i ∉ miss w := by
  classical
  let bad (w : Word) := (Finset.univ : Finset (Fin k → Mask)).filter
    (fun points => ∀ i, points i ∈ miss w)
  have cardBad (w : Word) : (bad w).card = (miss w).card ^ k := by
    let e : {points // points ∈ bad w} ≃ (Fin k → {x // x ∈ miss w}) :=
      { toFun := fun points i => ⟨points.val i, (Finset.mem_filter.mp points.prop).2 i⟩
        invFun := fun points => ⟨fun i => (points i).val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (points i).prop⟩⟩
        left_inv := fun _ => rfl
        right_inv := by intro points; funext i; exact Subtype.ext rfl }
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr e
  have coverSmall : (Finset.univ.biUnion bad).card <
      (Finset.univ : Finset (Fin k → Mask)).card := by
    have bound := Finset.card_biUnion_le (s := (Finset.univ : Finset Word)) (t := bad)
    simp_rw [cardBad] at bound
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact bound.trans_lt small
  obtain ⟨points, _, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card coverSmall
  refine ⟨points, fun w => ?_⟩
  by_contra! unwitnessed
  apply outside
  exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, unwitnessed⟩⟩

/-- Different weight bands can use different miss allowances in the same
hitting list. The total bound counts each band at its own allowance. -/
theorem exists_hitting_tuple_of_banded_counts {Word Band Mask : Type*}
    [Fintype Word] [Fintype Band] [Fintype Mask] [DecidableEq Band] [DecidableEq Mask]
    (band : Word → Band) (miss : Word → Finset Mask) (capCount capMiss : Band → ℕ) (k : ℕ)
    (count : ∀ b, ((Finset.univ : Finset Word).filter fun w => band w = b).card ≤ capCount b)
    (missBound : ∀ w, (miss w).card ≤ capMiss (band w))
    (small : (∑ b : Band, capCount b * capMiss b ^ k) < Fintype.card Mask ^ k) :
    ∃ points : Fin k → Mask, ∀ w, ∃ i, points i ∉ miss w := by
  apply exists_hitting_tuple_of_miss_sum_lt miss k
  apply lt_of_le_of_lt ?_ small
  rw [← Finset.sum_fiberwise (Finset.univ : Finset Word) band (fun w => (miss w).card ^ k)]
  apply Finset.sum_le_sum
  intro b _
  let words := (Finset.univ : Finset Word).filter fun w => band w = b
  calc
    (∑ w ∈ words, (miss w).card ^ k) ≤ ∑ _w ∈ words, capMiss b ^ k := by
      apply Finset.sum_le_sum
      intro w mem
      exact Nat.pow_le_pow_left (by simpa only [(Finset.mem_filter.mp mem).2] using missBound w) k
    _ = words.card * capMiss b ^ k := by simp
    _ ≤ capCount b * capMiss b ^ k := Nat.mul_le_mul_right _ (count b)

end BandedHittingProof

theorem solution {Word Band Mask : Type*}
    [Fintype Word] [Fintype Band] [Fintype Mask] [DecidableEq Band] [DecidableEq Mask]
    (band : Word → Band) (miss : Word → Finset Mask) (capCount capMiss : Band → ℕ) (k : ℕ)
    (count : ∀ b, ((Finset.univ : Finset Word).filter fun w => band w = b).card ≤ capCount b)
    (missBound : ∀ w, (miss w).card ≤ capMiss (band w))
    (small : (∑ b : Band, capCount b * capMiss b ^ k) < Fintype.card Mask ^ k) :
    ∃ points : Fin k → Mask, ∀ w, ∃ i, points i ∉ miss w := by
  exact BandedHittingProof.exists_hitting_tuple_of_banded_counts band miss capCount capMiss k count missBound small

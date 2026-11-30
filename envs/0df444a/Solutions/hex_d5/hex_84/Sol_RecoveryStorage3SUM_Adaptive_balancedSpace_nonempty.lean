-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.balancedSpace_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:06:34.680576+00:00
-- url     : https://prove2.me/submissions/1d356f5b-af8c-44d3-99ef-2442c1a3bfd2

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RS3_Q_ne
open RecoveryStorage3SUM.Adaptive

lemma part_card {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) :
    (part π i).card = (Finset.univ.filter fun a : A => π a = i).card := by
  unfold part
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.attach_eq_univ]

lemma modset_lower (n L i : ℕ) (hL : 0 < L) (hi : i < L) :
    n / L ≤ ((Finset.range n).filter fun j => j % L = i).card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (n / L))
    (t := (Finset.range n).filter fun j => j % L = i) (fun q => q * L + i) ?_ ?_
  · simpa using h
  · intro q hq
    simp only [Finset.coe_range, Set.mem_Iio] at hq
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨?_, ?_⟩
    · have h1 : (q + 1) * L ≤ n / L * L := Nat.mul_le_mul_right _ hq
      have h2 : n / L * L ≤ n := Nat.div_mul_le_self _ _
      nlinarith
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  · intro q _ q' _ hqq
    simp only at hqq
    have : q * L = q' * L := by omega
    exact Nat.eq_of_mul_eq_mul_right hL this

lemma modset_upper (n L i : ℕ) (hL : 0 < L) :
    ((Finset.range n).filter fun j => j % L = i).card ≤ (n + L - 1) / L := by
  have h := Finset.card_le_card_of_injOn (t := Finset.range ((n + L - 1) / L))
    (s := (Finset.range n).filter fun j => j % L = i) (fun j => j / L) ?_ ?_
  · simpa using h
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hL]
    have : j / L * L ≤ j := Nat.div_mul_le_self _ _
    rw [Nat.add_mul, one_mul]
    omega
  · intro j hj j' hj' hjj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hj hj'
    simp only at hjj
    have e1 := Nat.div_add_mod j L
    have e2 := Nat.div_add_mod j' L
    rw [hjj, hj.2] at e1
    rw [hj'.2] at e2
    omega

theorem main (A : Finset ℤ) (L : ℕ) (hL : 1 ≤ L) : (balancedSpace A L).Nonempty := by
  classical
  let e := A.equivFin
  let π : A → Fin L := fun a => ⟨(e a).val % L, Nat.mod_lt _ (by omega)⟩
  refine ⟨π, ?_⟩
  unfold balancedSpace
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  have hc : (part π i).card = ((Finset.range A.card).filter fun j => j % L = i.val).card := by
    rw [part_card]
    apply Finset.card_bij (fun a _ => (e a).val)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ha ⊢
      refine ⟨(e a).isLt, ?_⟩
      have := congrArg Fin.val ha
      simpa [π] using this
    · intro a _ b _ h
      exact e.injective (Fin.ext h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨e.symm ⟨j, hj.1⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Fin.ext
      simp [π, hj.2]
  rw [hc]
  exact ⟨modset_lower _ _ _ (by omega) i.isLt, modset_upper _ _ _ (by omega)⟩

end RS3_Q_ne

open RecoveryStorage3SUM.Adaptive in
theorem solution (A : Finset ℤ) (L : ℕ) (hL : 1 ≤ L) :
    (balancedSpace A L).Nonempty := by
  exact RS3_Q_ne.main A L hL

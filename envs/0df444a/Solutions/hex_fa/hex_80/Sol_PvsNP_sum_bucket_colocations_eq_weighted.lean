-- Prove2me | solution 1 for PvsNP.sum_bucket_colocations_eq_weighted
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T22:33:00.136072+00:00
-- url     : https://prove2.me/submissions/fa39674d-98a0-4e52-b361-63f7a2a94fc4

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

private theorem bucket_cut_phase_count (width base load : ℕ)
    (positive : 0 < width) (short : load ≤ width) :
    Nat.card {shift : Fin width //
      (base + shift.val) / width < (base + shift.val + load) / width} = load := by
  let _ : NeZero width := ⟨Nat.ne_of_gt positive⟩
  have divides (position : ℕ) : position / width < (position + load) / width ↔
      width ≤ position % width + load := by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le positive, Nat.succ_mul]
    have split : position / width * width + position % width = position := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod position width
    omega
  let start : Fin width := ⟨base % width, Nat.mod_lt _ positive⟩
  let rotate : Fin width ≃ Fin width := Equiv.addLeft start
  have rotatedValue (s : Fin width) : (rotate s).val = (base + s.val) % width := by
    change (start + s).val = _
    rw [Fin.val_add]
    change (base % width + s.val) % width = _
    exact Nat.mod_add_mod _ _ _
  let high : {r : Fin width // width ≤ r.val + load} ≃ Fin load := {
    toFun := fun r => ⟨r.val.val - (width - load), by
      have inside := r.val.isLt
      have large := r.property
      omega⟩
    invFun := fun i => ⟨⟨width - load + i.val, by have inside := i.isLt; omega⟩, by
      change width ≤ width - load + i.val + load
      omega⟩
    left_inv := fun r => Subtype.ext (Fin.ext (by have large := r.property; dsimp; omega))
    right_inv := fun i => Fin.ext (by dsimp; omega) }
  let separate : {shift : Fin width //
      (base + shift.val) / width < (base + shift.val + load) / width} ≃
      {r : Fin width // width ≤ r.val + load} :=
    Equiv.subtypeEquiv rotate (fun s => by rw [rotatedValue]; exact divides (base + s.val))
  rw [Nat.card_congr (separate.trans high), Nat.card_fin]

private theorem bucket_colocation_phase_count (width base distance : ℕ) (positive : 0 < width) :
    Nat.card {shift : Fin width //
      (base + shift.val) / width = (base + shift.val + distance) / width} = width - distance := by
  let separate (s : Fin width) : Prop :=
    (base + s.val) / width < (base + s.val + distance) / width
  have monotone (s : Fin width) :
      (base + s.val) / width ≤ (base + s.val + distance) / width :=
    Nat.div_le_div_right (Nat.le_add_right _ _)
  classical
  by_cases short : distance ≤ width
  · have counted := bucket_cut_phase_count width base distance positive short
    change Nat.card {s : Fin width // separate s} = distance at counted
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at counted
    have same := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin width))) separate
    rw [counted, Finset.card_univ, Fintype.card_fin] at same
    have sameBucket (s : Fin width) :
        ((base + s.val) / width = (base + s.val + distance) / width) ↔ ¬ separate s := by
      unfold separate
      constructor
      · intro eq
        rw [eq]
        exact lt_irrefl _
      · intro reverse
        exact Nat.le_antisymm (monotone s) (Nat.le_of_not_gt reverse)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.filter_congr (fun s _ => sameBucket s)]
    omega
  · have always (s : Fin width) : separate s := by
      change (base + s.val) / width < (base + s.val + distance) / width
      rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le positive, Nat.succ_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (by omega)
    let _ : IsEmpty {s : Fin width //
        (base + s.val) / width = (base + s.val + distance) / width} :=
      ⟨fun s => (Nat.ne_of_lt (always s.val)) s.property⟩
    rw [Nat.card_of_isEmpty, Nat.sub_eq_zero_of_le (by omega : width ≤ distance)]

theorem solution {Event : Type*} (events : Finset Event)
    (width : ℕ) (base distance weight : Event → ℕ) (positive : 0 < width) :
    (∑ shift : Fin width, ∑ e ∈ events,
      if (base e + shift.val) / width = (base e + shift.val + distance e) / width
      then weight e else 0) = ∑ e ∈ events, (width - distance e) * weight e := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have counted := bucket_colocation_phase_count width (base e) (distance e) positive
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at counted
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, counted]
  simp only [Nat.cast_id]

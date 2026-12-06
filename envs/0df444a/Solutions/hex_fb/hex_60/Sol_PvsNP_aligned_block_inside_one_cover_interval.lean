-- Prove2me | solution 1 for PvsNP.aligned_block_inside_one_cover_interval
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:33:08.379551+00:00
-- url     : https://prove2.me/submissions/b511f7ec-54f0-4c7c-910b-b261c25b8fc1

import Mathlib

set_option autoImplicit false

namespace PvsNP.SegmentedDefectIntervals

/-- A cut strictly inside one aligned block cannot spoil another one. -/
theorem distinct_block_cuts (origin width i j c : ℕ)
    (leftI : origin + width * i < c) (rightI : c < origin + width * (i + 1))
    (leftJ : origin + width * j < c) (rightJ : c < origin + width * (j + 1)) :
    i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · have endpoints : width * (i + 1) ≤ width * j := Nat.mul_le_mul_left width (by omega)
    omega
  · exact eq
  · have endpoints : width * (j + 1) ≤ width * i := Nat.mul_le_mul_left width (by omega)
    omega

/-- Fewer cuts than aligned blocks leave a block with no interior cut. -/
theorem exists_uncut_block (origin width blocks : ℕ) (cuts : Finset ℕ)
    (few : cuts.card < blocks) :
    ∃ i < blocks, ∀ c ∈ cuts, ¬ (origin + width * i < c ∧ c < origin + width * (i + 1)) := by
  classical
  by_contra failed
  push Not at failed
  have selected : ∀ i : Fin blocks, ∃ c : {x : ℕ // x ∈ cuts},
      origin + width * i.val < c.val ∧ c.val < origin + width * (i.val + 1) := by
    intro i
    obtain ⟨c, member, left, right⟩ := failed i.val i.isLt
    exact ⟨⟨c, member⟩, left, right⟩
  choose f hf using selected
  have injective : Function.Injective f := by
    intro i j equal
    apply Fin.ext
    have v := congrArg Subtype.val equal
    have a := hf i
    have b := hf j
    rw [v] at a
    exact distinct_block_cuts origin width i.val j.val (f j).val a.1 a.2 b.1 b.2
  have count := Fintype.card_le_of_injective f injective
  simp at count
  omega

/-- Even an overlapping interval cover needs one piece containing a full
aligned block if it uses fewer pieces than blocks. -/
theorem exists_block_in_interval_cover {I : Type} [Fintype I]
    (origin width blocks : ℕ) (positive : 0 < width) (lower upper : I → ℕ)
    (cover : ∀ x, origin ≤ x → x < origin + width * blocks →
      ∃ i, lower i ≤ x ∧ x < upper i)
    (few : Fintype.card I < blocks) :
    ∃ j < blocks, ∃ i, lower i ≤ origin + width * j ∧
      origin + width * (j + 1) ≤ upper i := by
  classical
  let cuts := Finset.univ.image upper
  have cards : cuts.card ≤ Fintype.card I := by
    simpa [cuts] using (Finset.card_image_le (s := (Finset.univ : Finset I)) (f := upper))
  obtain ⟨j, inside, clean⟩ := exists_uncut_block origin width blocks cuts (cards.trans_lt few)
  have point_inside : origin + width * j < origin + width * blocks := by
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left inside positive) origin
  obtain ⟨i, low, high⟩ := cover (origin + width * j) (Nat.le_add_right _ _) point_inside
  refine ⟨j, inside, i, low, ?_⟩
  have member : upper i ∈ cuts := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact Nat.not_lt.mp (fun h => clean (upper i) member ⟨high, h⟩)

/-- A half-open range of length at least twice the block width contains a
complete block whose beginning is a multiple of the width. -/
theorem aligned_subinterval (lower upper width : ℕ) (positive : 0 < width)
    (long : lower + 2 * width ≤ upper) :
    ∃ j, lower ≤ width * j ∧ width * (j + 1) ≤ upper := by
  let j := lower / width + 1
  have rem := Nat.mod_lt lower positive
  have exact := Nat.mod_add_div lower width
  refine ⟨j, ?_, ?_⟩
  · dsimp [j]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · dsimp [j]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

end PvsNP.SegmentedDefectIntervals

theorem solution {I : Type} [Fintype I]
    (origin width blocks : ℕ) (positive : 0 < width) (lower upper : I → ℕ)
    (cover : ∀ x, origin ≤ x → x < origin + width * blocks →
      ∃ i, lower i ≤ x ∧ x < upper i)
    (few : Fintype.card I < blocks) :
    ∃ j < blocks, ∃ i, lower i ≤ origin + width * j ∧
      origin + width * (j + 1) ≤ upper i := by 
  exact PvsNP.SegmentedDefectIntervals.exists_block_in_interval_cover origin width blocks positive lower upper cover few

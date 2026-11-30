-- Prove2me | solution 1 for CirclePackingConstants.maximal_packing_extra_pair_contact
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T07:02:16.094141+00:00
-- url     : https://prove2.me/submissions/f4409387-e426-4657-8061-11f4c5717358

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions


set_option autoImplicit false

namespace CirclePackingConstants

private theorem expand_coordinate {ι : Type} [Fintype ι]
    (i0 i1 : ι) (hne : i1 ≠ i0) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    ∃ v : ι → ℝ,
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
      (∃ i, v i = 0) ∧ (∃ i, v i = 1) ∧
      ∀ i j, (u i - u j) ^ 2 ≤ (v i - v j) ^ 2 := by
  classical
  obtain ⟨lo, -, hlo⟩ := Finset.exists_min_image Finset.univ u ⟨i0, Finset.mem_univ _⟩
  obtain ⟨hi, -, hhi⟩ := Finset.exists_max_image Finset.univ u ⟨i0, Finset.mem_univ _⟩
  have lower (i : ι) : u lo ≤ u i := hlo i (Finset.mem_univ _)
  have upper (i : ι) : u i ≤ u hi := hhi i (Finset.mem_univ _)
  by_cases heq : u hi = u lo
  · let v (i : ι) : ℝ := if i = i0 then 0 else 1
    refine ⟨v, fun i => ?_, ⟨i0, by simp [v]⟩, ⟨i1, by simp [v, hne]⟩, fun i j => ?_⟩
    · by_cases h : i = i0 <;> simp [v, h]
    · have hu_i : u i = u lo := le_antisymm (heq ▸ upper i) (lower i)
      have hu_j : u j = u lo := le_antisymm (heq ▸ upper j) (lower j)
      rw [hu_i, hu_j, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
  · let width := u hi - u lo
    have hwidth : 0 < width := sub_pos.mpr (lt_of_le_of_ne (upper lo) (Ne.symm heq))
    have hwidth' : width ≤ 1 := by dsimp [width]; linarith [(hu hi).2, (hu lo).1]
    let v (i : ι) : ℝ := (u i - u lo) / width
    refine ⟨v, fun i => ⟨div_nonneg (sub_nonneg.mpr (lower i)) hwidth.le, ?_⟩,
      ⟨lo, by simp [v]⟩, ⟨hi, div_self (ne_of_gt hwidth)⟩, fun i j => ?_⟩
    · exact (div_le_one hwidth).mpr (sub_le_sub_right (upper i) _)
    · have habs : |u i - u j| ≤ |v i - v j| := by
        dsimp [v]
        rw [← sub_div]
        have hs : u i - u lo - (u j - u lo) = u i - u j := by ring
        rw [hs, abs_div, abs_of_pos hwidth, le_div_iff₀ hwidth]
        exact mul_le_of_le_one_right (abs_nonneg _) hwidth'
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u i - u j), abs_nonneg (v i - v j)]) habs

/-- Independent coordinate expansions produce a configuration touching all four sides. -/
theorem touch_four_sides (n : ℕ) (hn : 2 ≤ n)
    (p : Fin n → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ q : Fin n → Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      ∀ i j, sqDist (p i) (p j) ≤ sqDist (q i) (q j) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  obtain ⟨x, hx, hx0, hx1, hd_x⟩ :=
    expand_coordinate i0 i1 hne (fun i => (p i).1) (fun i => ⟨(hp i).1, (hp i).2.1⟩)
  obtain ⟨y, hy, hy0, hy1, hd_y⟩ :=
    expand_coordinate i0 i1 hne (fun i => (p i).2) (fun i => (hp i).2.2)
  exact ⟨fun i => (x i, y i), fun i => ⟨(hx i).1, (hx i).2, hy i⟩,
    hx0, hx1, hy0, hy1, fun i j => add_le_add (hd_x i j) (hd_y i j)⟩

theorem thirty_six_touch_four_sides
    (p : Fin 36 → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ q : Fin 36 → Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      ∀ i j, sqDist (p i) (p j) ≤ sqDist (q i) (q j) :=
  touch_four_sides 36 (by decide) p hp

end CirclePackingConstants



open Set
open scoped BigOperators

set_option autoImplicit false

namespace CirclePackingConstants

/-- A square configuration touching all four sides with a fixed separation. -/
structure FourSideFeasible (n : ℕ) (s : ℝ) (p : Fin n → Point) : Prop where
  box : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1
  left : ∃ i, (p i).1 = 0
  right : ∃ i, (p i).1 = 1
  bottom : ∃ i, (p i).2 = 0
  top : ∃ i, (p i).2 = 1
  separated : ∀ i j, i ≠ j → s ^ 2 ≤ sqDist (p i) (p j)

private theorem wall_closed (n : ℕ) (coord : Point → ℝ) (hc : Continuous coord) (v : ℝ) :
    IsClosed {p : Fin n → Point | ∃ i, coord (p i) = v} := by
  have heq : {p : Fin n → Point | ∃ i, coord (p i) = v} =
      ⋃ i : Fin n, {p : Fin n → Point | coord (p i) = v} := by
    ext p
    simp
  rw [heq]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq (hc.comp (continuous_apply i)) continuous_const

theorem four_side_feasible_compact (n : ℕ) (s : ℝ) :
    IsCompact {p : Fin n → Point | FourSideFeasible n s p} := by
  let S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let home : Set (Fin n → Point) := Set.pi Set.univ (fun _ => S)
  let left : Set (Fin n → Point) := {p | ∃ i, (p i).1 = 0}
  let right : Set (Fin n → Point) := {p | ∃ i, (p i).1 = 1}
  let bottom : Set (Fin n → Point) := {p | ∃ i, (p i).2 = 0}
  let top : Set (Fin n → Point) := {p | ∃ i, (p i).2 = 1}
  let sep : Set (Fin n → Point) := {p | ∀ i j, i ≠ j → s ^ 2 ≤ sqDist (p i) (p j)}
  have hcompact : IsCompact home :=
    isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)
  have hsep : IsClosed sep := by
    have heq : sep = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j),
        {p : Fin n → Point | s ^ 2 ≤ sqDist (p i) (p j)} := by
      ext p
      simp [sep]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    apply isClosed_le continuous_const
    unfold sqDist
    fun_prop
  have hleft : IsClosed left := wall_closed n Prod.fst continuous_fst 0
  have hright : IsClosed right := wall_closed n Prod.fst continuous_fst 1
  have hbottom : IsClosed bottom := wall_closed n Prod.snd continuous_snd 0
  have htop : IsClosed top := wall_closed n Prod.snd continuous_snd 1
  have heq : {p : Fin n → Point | FourSideFeasible n s p} =
      home ∩ (left ∩ (right ∩ (bottom ∩ (top ∩ sep)))) := by
    ext p
    have hbox : p ∈ home ↔
        ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1 := by
      constructor
      · intro hh i
        obtain ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩ := hh i (Set.mem_univ _)
        exact ⟨hx0,hx1,hy0,hy1⟩
      · intro hh i _
        obtain ⟨hx0,hx1,hy0,hy1⟩ := hh i
        exact ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hbox]
    constructor
    · intro h
      exact ⟨h.box, h.left, h.right, h.bottom, h.top, h.separated⟩
    · rintro ⟨hb, hl, hr, hbot, ht, hs⟩
      exact ⟨hb, hl, hr, hbot, ht, hs⟩
  rw [heq]
  exact hcompact.inter_right (hleft.inter (hright.inter (hbottom.inter (htop.inter hsep))))

noncomputable def contactCost (n : ℕ) (p : Fin n → Point) : ℝ :=
  ∑ i, ((p i).1 * (1 - (p i).1) + (p i).2)

theorem exists_four_side_minimizer (n : ℕ) (s : ℝ)
    (p : Fin n → Point) (hp : FourSideFeasible n s p) :
    ∃ q : Fin n → Point, FourSideFeasible n s q ∧
      ∀ r : Fin n → Point, FourSideFeasible n s r → contactCost n q ≤ contactCost n r := by
  have hcost : Continuous (contactCost n) := by
    unfold contactCost
    fun_prop
  exact (four_side_feasible_compact n s).exists_isMinOn ⟨p, hp⟩ hcost.continuousOn

private theorem exists_safe_lower_move {n : ℕ} {s : ℝ} {p : Fin n → Point}
    (hp : FourSideFeasible n s p) (i : Fin n) (hi0 : 0 < (p i).2) (hi1 : (p i).2 < 1)
    (hno : ¬ ∃ j, i ≠ j ∧ (p j).2 < (p i).2 ∧ sqDist (p i) (p j) = s ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ FourSideFeasible n s (Function.update p i ((p i).1, (p i).2 - δ)) := by
  classical
  let margin (j : Fin n) :=
    if i ≠ j ∧ (p j).2 < (p i).2 then sqDist (p i) (p j) - s ^ 2 else 1
  have hmargin (j : Fin n) : 0 < margin j := by
    dsimp [margin]
    split_ifs with h
    · apply sub_pos.mpr
      exact lt_of_le_of_ne (hp.separated i j h.1) (fun he => hno ⟨j, h.1, h.2, he.symm⟩)
    · norm_num
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ margin ⟨i, Finset.mem_univ _⟩
  let δ := min ((p i).2 / 2) (margin j0 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith [hmargin j0])
  have hδy : δ ≤ (p i).2 / 2 := min_le_left _ _
  have hδm (j : Fin n) : δ ≤ margin j / 4 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (hj0 j (Finset.mem_univ _)) (by norm_num))
  let q : Fin n → Point := Function.update p i ((p i).1, (p i).2 - δ)
  have hqi : q i = ((p i).1, (p i).2 - δ) := by simp [q]
  have hqj {j : Fin n} (hj : j ≠ i) : q j = p j := by simp [q, hj]
  have hx (j : Fin n) : (q j).1 = (p j).1 := by
    rcases eq_or_ne j i with rfl | hj
    · rw [hqi]
    · rw [hqj hj]
  have hsep (j : Fin n) (hj : j ≠ i) : s ^ 2 ≤ sqDist (q i) (q j) := by
    rw [hqi, hqj hj]
    unfold sqDist
    dsimp only
    by_cases hy : (p j).2 < (p i).2
    · have hsmall := hδm j
      have hcond : i ≠ j ∧ (p j).2 < (p i).2 := ⟨hj.symm, hy⟩
      simp only [margin, if_pos hcond] at hsmall
      unfold sqDist at hsmall
      have hmult : 0 ≤ (1 - ((p i).2 - (p j).2)) * δ :=
        mul_nonneg (by linarith [(hp.box i).2.2.2, (hp.box j).2.2.1]) hδ.le
      nlinarith only [hsmall, hδ, sq_nonneg δ, hmult]
    · have hbase := hp.separated i j hj.symm
      unfold sqDist at hbase
      have hmult : 0 ≤ ((p j).2 - (p i).2) * δ :=
        mul_nonneg (sub_nonneg.mpr (le_of_not_gt hy)) hδ.le
      nlinarith only [hbase, hmult, sq_nonneg δ]
  have hq : FourSideFeasible n s q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [hqi]
        dsimp only
        exact ⟨(hp.box i).1, (hp.box i).2.1, by linarith, by linarith⟩
      · rw [hqj hj]
        exact hp.box j
    · obtain ⟨j, hj⟩ := hp.left
      exact ⟨j, (hx j).trans hj⟩
    · obtain ⟨j, hj⟩ := hp.right
      exact ⟨j, (hx j).trans hj⟩
    · obtain ⟨j, hj⟩ := hp.bottom
      have hji : j ≠ i := by
        intro h
        subst j
        linarith
      exact ⟨j, by rw [hqj hji, hj]⟩
    · obtain ⟨j, hj⟩ := hp.top
      have hji : j ≠ i := by
        intro h
        subst j
        linarith
      exact ⟨j, by rw [hqj hji, hj]⟩
    · intro a b hab
      rcases eq_or_ne a i with rfl | ha
      · exact hsep b hab.symm
      · by_cases hb : b = i
        · subst b
          have hcomm : sqDist (q a) (q i) = sqDist (q i) (q a) := by unfold sqDist; ring
          rw [hcomm]
          exact hsep a ha
        · rw [hqj ha, hqj hb]
          exact hp.separated a b hab
  exact ⟨δ, hδ, hq⟩

private theorem contactCost_lt_of_one_edit {n : ℕ} (p q : Fin n → Point) (i : Fin n)
    (hsame : ∀ j, j ≠ i → q j = p j)
    (hbetter : (q i).1 * (1 - (q i).1) + (q i).2 <
      (p i).1 * (1 - (p i).1) + (p i).2) :
    contactCost n q < contactCost n p := by
  unfold contactCost
  apply Finset.sum_lt_sum
  · intro j _
    rcases eq_or_ne j i with rfl | hj
    · exact hbetter.le
    · rw [hsame j hj]
  · exact ⟨i, Finset.mem_univ _, hbetter⟩

/-- A point away from the horizontal walls of a minimizer has an active
    distance constraint to a strictly lower point. -/
theorem bottom_contact_of_minimizer {n : ℕ} {s : ℝ} {p : Fin n → Point}
    (hp : FourSideFeasible n s p)
    (hminimum : ∀ r : Fin n → Point, FourSideFeasible n s r → contactCost n p ≤ contactCost n r)
    (i : Fin n) (hi0 : 0 < (p i).2) (hi1 : (p i).2 < 1) :
    ∃ j, i ≠ j ∧ (p j).2 < (p i).2 ∧ sqDist (p i) (p j) = s ^ 2 := by
  by_contra hno
  obtain ⟨δ, hδ, hq⟩ := exists_safe_lower_move hp i hi0 hi1 hno
  let q : Fin n → Point := Function.update p i ((p i).1, (p i).2 - δ)
  have hlower := contactCost_lt_of_one_edit p q i
    (fun j hj => by simp [q, hj])
    (by simp [q]; linarith)
  exact (hminimum q hq).not_gt hlower

private def swapAxes {n : ℕ} (p : Fin n → Point) (i : Fin n) : Point :=
  ((p i).2, (p i).1)

private theorem swapAxes_feasible {n : ℕ} {s : ℝ} {p : Fin n → Point}
    (hp : FourSideFeasible n s p) : FourSideFeasible n s (swapAxes p) := by
  refine ⟨fun i => ?_, hp.bottom, hp.top, hp.left, hp.right, fun i j hij => ?_⟩
  · obtain ⟨hx0, hx1, hy0, hy1⟩ := hp.box i
    exact ⟨hy0, hy1, hx0, hx1⟩
  · simpa only [swapAxes, sqDist, add_comm] using hp.separated i j hij

/-- A point in the left half of a minimizer, away from the left wall,
    has an active constraint to a strictly leftward point. -/
theorem left_contact_of_minimizer {n : ℕ} {s : ℝ} {p : Fin n → Point}
    (hp : FourSideFeasible n s p)
    (hminimum : ∀ r : Fin n → Point, FourSideFeasible n s r → contactCost n p ≤ contactCost n r)
    (i : Fin n) (hi0 : 0 < (p i).1) (hiHalf : (p i).1 ≤ 1 / 2) :
    ∃ j, i ≠ j ∧ (p j).1 < (p i).1 ∧ sqDist (p i) (p j) = s ^ 2 := by
  by_contra hno
  have hnoSwap : ¬ ∃ j, i ≠ j ∧ (swapAxes p j).2 < (swapAxes p i).2 ∧
      sqDist (swapAxes p i) (swapAxes p j) = s ^ 2 := by
    rintro ⟨j, hij, hj, he⟩
    exact hno ⟨j, hij, hj, by simpa only [swapAxes, sqDist, add_comm] using he⟩
  have hi1 : (swapAxes p i).2 < 1 := lt_of_le_of_lt hiHalf (by norm_num)
  obtain ⟨δ, hδ, hs⟩ := exists_safe_lower_move (swapAxes_feasible hp) i hi0 hi1 hnoSwap
  let q := swapAxes (Function.update (swapAxes p) i ((p i).2, (p i).1 - δ))
  have hq : FourSideFeasible n s q := swapAxes_feasible hs
  have hsum := contactCost_lt_of_one_edit p q i (fun j hj => by simp [q, swapAxes, hj]) (by
    simp only [q, swapAxes, Function.update_self]
    have hsign : 0 ≤ (1 - 2 * (p i).1) * δ := mul_nonneg (by linarith) hδ.le
    nlinarith only [hsign, sq_pos_of_pos hδ])
  exact (hminimum q hq).not_gt hsum

private def reflectX {n : ℕ} (p : Fin n → Point) (i : Fin n) : Point :=
  (1 - (p i).1, (p i).2)

private theorem reflectX_distance {n : ℕ} (p : Fin n → Point) (i j : Fin n) :
    sqDist (reflectX p i) (reflectX p j) = sqDist (p i) (p j) := by
  unfold reflectX sqDist
  ring

private theorem reflectX_feasible {n : ℕ} {s : ℝ} {p : Fin n → Point}
    (hp : FourSideFeasible n s p) : FourSideFeasible n s (reflectX p) := by
  refine ⟨fun i => ?_, ?_, ?_, hp.bottom, hp.top, fun i j hij => ?_⟩
  · obtain ⟨hx0, hx1, hy0, hy1⟩ := hp.box i
    exact ⟨sub_nonneg.mpr hx1, sub_le_self _ hx0, hy0, hy1⟩
  · obtain ⟨i, hi⟩ := hp.right
    exact ⟨i, by simp [reflectX, hi]⟩
  · obtain ⟨i, hi⟩ := hp.left
    exact ⟨i, by simp [reflectX, hi]⟩
  · rw [reflectX_distance]
    exact hp.separated i j hij

private theorem reflectX_cost {n : ℕ} (p : Fin n → Point) :
    contactCost n (reflectX p) = contactCost n p := by
  unfold contactCost
  apply Finset.sum_congr rfl
  intro i _
  unfold reflectX
  ring

/-- Reflection yields the corresponding active constraint on the right half. -/
theorem right_contact_of_minimizer {n : ℕ} {s : ℝ} {p : Fin n → Point}
    (hp : FourSideFeasible n s p)
    (hminimum : ∀ r : Fin n → Point, FourSideFeasible n s r → contactCost n p ≤ contactCost n r)
    (i : Fin n) (hi1 : (p i).1 < 1) (hiHalf : 1 / 2 ≤ (p i).1) :
    ∃ j, i ≠ j ∧ (p i).1 < (p j).1 ∧ sqDist (p i) (p j) = s ^ 2 := by
  have hminReflected (r : Fin n → Point) (hr : FourSideFeasible n s r) :
      contactCost n (reflectX p) ≤ contactCost n r := by
    rw [reflectX_cost]
    exact hminimum r hr
  obtain ⟨j, hij, hj, hd⟩ := left_contact_of_minimizer (reflectX_feasible hp) hminReflected i
    (sub_pos.mpr hi1) (by change 1 - (p i).1 ≤ 1 / 2; linarith)
  exact ⟨j, hij, by change 1 - (p j).1 < 1 - (p i).1 at hj; linarith,
    by simpa only [reflectX_distance] using hd⟩

end CirclePackingConstants

open Set Filter
open scoped Topology BigOperators

namespace CirclePackingConstants
namespace ContactRank

variable {n : ℕ}

abbrev Move (p v : Fin n → Point) (t : ℝ) (i : Fin n) : Point :=
  ((p i).1+t*(v i).1,(p i).2+t*(v i).2)

noncomputable def Energy (p : Fin n → Point) : ℝ :=
  ∑ i, (((p i).1-1/2)^2+((p i).2-1/2)^2)

private theorem coordinate_safe (x w : ℝ) (hx : 0≤ x ∧ x≤1)
    (fixed : x=0 ∨ x=1 → w=0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0≤ x+t*w ∧ x+t*w≤1 := by
  by_cases ends : x=0 ∨ x=1
  · filter_upwards with t
    simpa [fixed ends] using hx
  · have interior : x ∈ Ioo (0:ℝ) 1 := ⟨by rcases hx with ⟨l,u⟩; by_contra! h; exact ends (Or.inl (by linarith)),
        by rcases hx with ⟨l,u⟩; by_contra! h; exact ends (Or.inr (by linarith))⟩
    have cont : Continuous (fun t : ℝ => x+t*w) := by fun_prop
    have initial : (fun t : ℝ => x+t*w) 0 ∈ Ioo (0:ℝ) 1 := by simpa using interior
    filter_upwards [cont.continuousAt (isOpen_Ioo.mem_nhds initial)] with t ht
    exact ⟨ht.1.le,ht.2.le⟩

private theorem pair_safe (p v : Fin n → Point) (s : ℝ) (i j : Fin n)
    (sep : s^2 ≤ sqDist (p i) (p j))
    (tangent : sqDist (p i) (p j)=s^2 →
      ((p i).1-(p j).1)*((v i).1-(v j).1)+((p i).2-(p j).2)*((v i).2-(v j).2)=0) :
    ∀ᶠ t : ℝ in 𝓝 0, s^2 ≤ sqDist (Move p v t i) (Move p v t j) := by
  by_cases active : sqDist (p i) (p j)=s^2
  · filter_upwards with t
    have dot := tangent active
    calc
      s^2 = sqDist (p i) (p j) := active.symm
      _ ≤ sqDist (p i) (p j) + t^2*(((v i).1-(v j).1)^2+((v i).2-(v j).2)^2) :=
        le_add_of_nonneg_right (by positivity)
      _ = sqDist (Move p v t i) (Move p v t j) := by
        unfold sqDist
        dsimp only
        have term := congrArg (fun z : ℝ => 2*t*z) dot
        nlinarith only [term]
  · have cont : Continuous (fun t : ℝ => sqDist (Move p v t i) (Move p v t j)) := by unfold sqDist; fun_prop
    have interior : sqDist (Move p v 0 i) (Move p v 0 j) ∈ Ioi (s^2) := by
      simpa [Move] using (lt_of_le_of_ne sep (Ne.symm active))
    filter_upwards [cont.continuousAt (isOpen_Ioi.mem_nhds interior)] with t ht
    exact ht.le

/-- With the walls fixed, increasing the first variation of every active
    pair produces a configuration with strictly larger minimum separation. -/
theorem no_common_rise {s : ℝ} {q : Fin n → Point} (h : FourSideFeasible n s q)
    (maximal : ∀ r : Fin n → Point, (∀ i, 0≤ (r i).1 ∧ (r i).1≤1 ∧ 0≤ (r i).2 ∧ (r i).2≤1) →
      ∃ i j, i≠j ∧ sqDist (r i) (r j)≤ s^2) (v : Fin n → Point)
    (wx : ∀ i, (q i).1=0 ∨ (q i).1=1 → (v i).1=0)
    (wy : ∀ i, (q i).2=0 ∨ (q i).2=1 → (v i).2=0)
    (rise : ∀ i j, i≠j → sqDist (q i) (q j)=s^2 →
      0< ((q i).1-(q j).1)*((v i).1-(v j).1)+((q i).2-(q j).2)*((v i).2-(v j).2)) : False := by
  have ex := Filter.eventually_all.mpr (fun i => coordinate_safe _ _ ⟨(h.box i).1,(h.box i).2.1⟩ (wx i))
  have ey := Filter.eventually_all.mpr (fun i => coordinate_safe _ _ (h.box i).2.2 (wy i))
  have pairs : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i≠j → 0< t → s^2< sqDist (Move q v t i) (Move q v t j) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases ne : i=j
    · exact Filter.Eventually.of_forall fun _ hh => False.elim (hh ne)
    by_cases active : sqDist (q i) (q j)=s^2
    · filter_upwards with t
      intro _ ht
      have dot := rise i j ne active
      have pos := mul_pos (show 0<2*t by positivity) dot
      have extra : 0≤ t^2*(((v i).1-(v j).1)^2+((v i).2-(v j).2)^2) := by positivity
      unfold sqDist at active ⊢
      dsimp only
      nlinarith only [pos,extra,active]
    · have cont : Continuous (fun t : ℝ => sqDist (Move q v t i) (Move q v t j)) := by unfold sqDist; fun_prop
      have initial : sqDist (Move q v 0 i) (Move q v 0 j) ∈ Ioi (s^2) := by
        simpa [Move] using (lt_of_le_of_ne (h.separated i j ne) (Ne.symm active))
      filter_upwards [cont.continuousAt (isOpen_Ioi.mem_nhds initial)] with t ht
      exact fun _ _ => ht
  have impossible : ∀ᶠ t : ℝ in 𝓝 0, ¬0< t := by
    filter_upwards [ex,ey,pairs] with t hx hy hd
    intro ht
    obtain ⟨i,j,ne,close⟩ := maximal (Move q v t) (fun i => ⟨(hx i).1,(hx i).2,hy i⟩)
    exact (not_lt_of_ge close) (hd i j ne ht)
  obtain ⟨e,positive,ball⟩ := Metric.eventually_nhds_iff.mp impossible
  have ht : 0< e/2 := by positivity
  exact ball (show dist (e/2) 0< e by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; linarith) ht

theorem exists_rigid {n : ℕ} {s : ℝ} {p : Fin n → Point} (h : FourSideFeasible n s p) :
    ∃ q, FourSideFeasible n s q ∧ ∀ v : Fin n → Point,
      (∀ i, (q i).1=0 ∨ (q i).1=1 → (v i).1=0) →
      (∀ i, (q i).2=0 ∨ (q i).2=1 → (v i).2=0) →
      (∀ i j, i≠j → sqDist (q i) (q j)=s^2 →
        ((q i).1-(q j).1)*((v i).1-(v j).1)+((q i).2-(q j).2)*((v i).2-(v j).2)=0) →
      ∀ i, v i=(0,0) := by
  classical
  have cont : Continuous (Energy (n:=n)) := by unfold Energy; fun_prop
  obtain ⟨q,hq,hmax⟩ := (four_side_feasible_compact n s).exists_isMaxOn ⟨p,h⟩ cont.continuousOn
  change FourSideFeasible n s q at hq
  refine ⟨q,hq,?_⟩
  intro v wallx wally tang
  have ex : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0≤ (Move q v t i).1 ∧ (Move q v t i).1≤1 :=
    Filter.eventually_all.mpr fun i => coordinate_safe _ _ ⟨(hq.box i).1,(hq.box i).2.1⟩ (wallx i)
  have ey : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0≤ (Move q v t i).2 ∧ (Move q v t i).2≤1 :=
    Filter.eventually_all.mpr fun i => coordinate_safe _ _ (hq.box i).2.2 (wally i)
  have ep : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i≠j → s^2≤ sqDist (Move q v t i) (Move q v t j) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases ne : i=j
    · exact Filter.Eventually.of_forall fun _ h => False.elim (h ne)
    · filter_upwards [pair_safe q v s i j (hq.separated i j ne) (tang i j ne)] with t ht
      exact fun _ => ht
  have good : ∀ᶠ t : ℝ in 𝓝 0, FourSideFeasible n s (Move q v t) := by
    filter_upwards [ex,ey,ep] with t xx yy ss
    refine ⟨fun i => ⟨(xx i).1,(xx i).2,yy i⟩,?_,?_,?_,?_,ss⟩
    · obtain ⟨i,hi⟩ := hq.left
      exact ⟨i,by simp [Move,hi,wallx i (Or.inl hi)]⟩
    · obtain ⟨i,hi⟩ := hq.right
      exact ⟨i,by simp [Move,hi,wallx i (Or.inr hi)]⟩
    · obtain ⟨i,hi⟩ := hq.bottom
      exact ⟨i,by simp [Move,hi,wally i (Or.inl hi)]⟩
    · obtain ⟨i,hi⟩ := hq.top
      exact ⟨i,by simp [Move,hi,wally i (Or.inr hi)]⟩
  obtain ⟨ε,hε,ball⟩ := Metric.eventually_nhds_iff.mp good
  let t := ε/2
  have ht : 0< t := by dsimp [t]; positivity
  have hp' : dist t 0 < ε := by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; dsimp [t]; linarith
  have hm' : dist (-t) 0 < ε := by simpa [Real.dist_eq,abs_neg] using hp'
  have upper (r : Fin n → Point) (hr : FourSideFeasible n s r) : Energy r ≤ Energy q := hmax hr
  have hpmax := upper _ (ball hp')
  have hmmax := upper _ (ball hm')
  let speed (i : Fin n) := (v i).1^2+(v i).2^2
  have identity : Energy (Move q v t)+Energy (Move q v (-t)) =
      2*Energy q + (2*t^2)*(∑ i, speed i) := by
    simp only [Energy,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [speed,Move]
    ring
  have nonnegative (i : Fin n) : 0≤ speed i := by dsimp [speed]; positivity
  have zero : (∑ i, speed i)≤0 := by
    by_contra! pos
    have hp : 0< (2*t^2)*(∑ i, speed i) := by positivity
    linarith
  intro i
  have small : speed i ≤ ∑ j, speed j := Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ i)
  have vanish := small.trans zero
  dsimp [speed] at vanish
  apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg (v i).1,sq_nonneg (v i).2]

end ContactRank
end CirclePackingConstants

namespace CirclePackingContactMatching

/-- Every input coordinate of an injective linear map can be assigned
    a different output row on which that coordinate may occur. -/
theorem distinct_rows {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq J]
    (A : (I → K) →ₗ[K] (J → K)) (inj : Function.Injective A)
    (rows : I → Finset J)
    (zero : ∀ x j, (∀ i, j∈rows i → x i=0) → A x j=0) :
    ∃ f : I → J, Function.Injective f ∧ ∀ i, f i∈rows i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' rows).mp
  intro s
  let t := s.biUnion rows
  let ext : (s → K) →ₗ[K] (I → K) :=
    { toFun := fun x i => if h : i∈s then x ⟨i,h⟩ else 0
      map_add' := by intro x y; funext i; by_cases h : i∈s <;> simp [h]
      map_smul' := by intro c x; funext i; by_cases h : i∈s <;> simp [h] }
  let restrict : (J → K) →ₗ[K] (t → K) :=
    { toFun := fun y j => y j.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let B := restrict.comp (A.comp ext)
  have full : Function.Injective B := by
    intro x y xy
    have equal : ext x=ext y := by
      apply inj
      funext j
      by_cases hj : j∈t
      · exact congrFun xy ⟨j,hj⟩
      · have outside (z : s → K) : A (ext z) j=0 := by
          apply zero
          intro i hi
          have none : i∉s := fun h => hj (Finset.mem_biUnion.mpr ⟨i,h,hi⟩)
          simp [ext,none]
        rw [outside x,outside y]
    funext i
    simpa [ext,i.property] using congrFun equal i.val
  have bound := LinearMap.finrank_le_finrank_of_injective full
  simp only [Module.finrank_pi,Fintype.card_coe] at bound
  exact bound

end CirclePackingContactMatching

namespace CirclePackingConstants.ContactRank

variable {n : ℕ}

abbrev Coordinate (n : ℕ) := Fin n × Bool
abbrev Contact (n : ℕ) := Sum (Coordinate n) (Fin n × Fin n)

def atWall (q : Fin n → Point) (a : Coordinate n) : Prop :=
  let z := if a.2 then (q a.1).2 else (q a.1).1
  z = 0 ∨ z = 1

def isEdge (q : Fin n → Point) (s : ℝ) (e : Fin n × Fin n) : Prop :=
  e.1 < e.2 ∧ sqDist (q e.1) (q e.2) = s^2

def incident (q : Fin n → Point) (s : ℝ) (a : Coordinate n) : Contact n → Prop
  | .inl b => a=b ∧ atWall q b
  | .inr e => (a.1=e.1 ∨ a.1=e.2) ∧ isEdge q s e

noncomputable def derivative (q : Fin n → Point) (s : ℝ) :
    (Coordinate n → ℝ) →ₗ[ℝ] (Contact n → ℝ) := by
  classical
  let row (x : Coordinate n → ℝ) : Contact n → ℝ
    | .inl b => if atWall q b then x b else 0
    | .inr (i,j) => if isEdge q s (i,j) then
        ((q i).1-(q j).1)*(x (i,false)-x (j,false))+
        ((q i).2-(q j).2)*(x (i,true)-x (j,true)) else 0
  exact {
    toFun := row
    map_add' := by
      intro x y
      funext b
      rcases b with b | ⟨i,j⟩
      · by_cases h : atWall q b <;> simp [row,h]
      · by_cases h : isEdge q s (i,j) <;> simp [row,h] <;> ring
    map_smul' := by
      intro c x
      funext b
      rcases b with b | ⟨i,j⟩
      · by_cases h : atWall q b <;> simp [row,h]
      · by_cases h : isEdge q s (i,j) <;> simp [row,h] <;> ring }

theorem exists_injective_derivative {s : ℝ} {p : Fin n → Point} (h : FourSideFeasible n s p) :
    ∃ q, FourSideFeasible n s q ∧ Function.Injective (derivative q s) := by
  classical
  obtain ⟨q,hq,rigid⟩ := exists_rigid h
  let A := derivative q s
  have inject : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let v (i : Fin n) : Point := (x (i,false), x (i,true))
    have wall (a : Coordinate n) (ha : atWall q a) : x a = 0 := by
      have hz := congrFun hx (.inl a)
      simpa [A,derivative,ha] using hz
    have edge (i j : Fin n) (hij : i < j) (d : sqDist (q i) (q j) = s^2) :
        ((q i).1-(q j).1)*((v i).1-(v j).1)+
        ((q i).2-(q j).2)*((v i).2-(v j).2) = 0 := by
      have he : isEdge q s (i,j) := ⟨hij,d⟩
      have hz := congrFun hx (.inr (i,j))
      simpa [v,A,derivative,he] using hz
    have vanish := rigid v (fun i hi => wall (i,false) (by simpa [atWall] using hi))
        (fun i hi => wall (i,true) (by simpa [atWall] using hi)) (by
          intro i j ne d
          rcases lt_or_gt_of_ne ne with lt | gt
          · exact edge i j lt d
          · have rev : sqDist (q j) (q i) = s^2 := by
              calc
                _ = sqDist (q i) (q j) := by unfold sqDist; ring
                _ = _ := d
            have hrev := edge j i gt rev
            linarith only [hrev])
    funext a
    rcases a with ⟨i,b⟩
    cases b
    · exact congrArg Prod.fst (vanish i)
    · exact congrArg Prod.snd (vanish i)
  exact ⟨q,hq,inject⟩

theorem exists_assigned_contacts {s : ℝ} {p : Fin n → Point} (h : FourSideFeasible n s p) :
    ∃ q, FourSideFeasible n s q ∧ ∃ f : Coordinate n → Contact n,
      Function.Injective f ∧ ∀ a, incident q s a (f a) := by
  classical
  obtain ⟨q,hq,inject⟩ := exists_injective_derivative h
  let A := derivative q s
  let rows (a : Coordinate n) := Finset.univ.filter (incident q s a)
  have member (a : Coordinate n) (b : Contact n) : b ∈ rows a ↔ incident q s a b := by
    simp [rows]
  obtain ⟨f,hf,inc⟩ := CirclePackingContactMatching.distinct_rows A inject rows (by
    intro x b hx
    rcases b with a | ⟨i,j⟩
    · by_cases active : atWall q a
      · have h0 := hx a ((member _ _).mpr ⟨rfl,active⟩)
        simp [A,derivative,active,h0]
      · simp [A,derivative,active]
    · by_cases active : isEdge q s (i,j)
      · have hi (b : Bool) := hx (i,b) ((member _ _).mpr ⟨Or.inl rfl,active⟩)
        have hj (b : Bool) := hx (j,b) ((member _ _).mpr ⟨Or.inr rfl,active⟩)
        simp [A,derivative,active,hi,hj]
      · simp [A,derivative,active])
  exact ⟨q,hq,f,hf,fun a => (member _ _).mp (inc a)⟩

end CirclePackingConstants.ContactRank

namespace CirclePackingConstants.ContactRank

private noncomputable def augment {I J : Type*} (A : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (w : J → ℝ) :
    (Option I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun x := A (fun i => x (some i)) - x none • w
  map_add' x y := by
    change A ((fun i => x (some i))+(fun i => y (some i))) - (x none+y none) • w = _
    rw [map_add,add_smul]
    abel
  map_smul' c x := by
    change A (c • (fun i => x (some i))) - (c*x none) • w = c • (A _ - x none • w)
    rw [map_smul,smul_sub,mul_smul]

private theorem augment_injective {I J : Type*} (A : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (w : J → ℝ)
    (inj : Function.Injective A) (outside : ∀ x, A x ≠ w) : Function.Injective (augment A w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change A (fun i => x (some i)) - x none • w = 0 at hx
  have eq := sub_eq_zero.mp hx
  by_cases t : x none=0
  · rw [t,zero_smul] at eq
    have vanish : (fun i => x (some i))=0 := inj (eq.trans A.map_zero.symm)
    funext i
    cases i with
    | none => exact t
    | some i => exact congrFun vanish i
  · exfalso
    apply outside ((x none)⁻¹ • (fun i => x (some i)))
    rw [map_smul,eq,smul_smul,inv_mul_cancel₀ t,one_smul]

variable {n : ℕ}

noncomputable def edgeUnit (q : Fin n → Point) (s : ℝ) : Contact n → ℝ := by
  classical
  exact fun t => match t with
    | .inl _ => 0
    | .inr e => if isEdge q s e then 1 else 0

theorem edgeUnit_not_attained {s : ℝ} {q : Fin n → Point} (hq : FourSideFeasible n s q)
    (maximal : ∀ r : Fin n → Point, (∀ i, 0≤ (r i).1 ∧ (r i).1≤1 ∧ 0≤ (r i).2 ∧ (r i).2≤1) →
      ∃ i j, i≠j ∧ sqDist (r i) (r j)≤ s^2) :
    ∀ x, derivative q s x≠edgeUnit q s := by
  classical
  intro x hx
  let v (i : Fin n) : Point := (x (i,false),x (i,true))
  have wall (a : Coordinate n) (ha : atWall q a) : x a=0 := by
    have h := congrFun hx (Sum.inl a)
    simpa [edgeUnit,derivative,ha] using h
  have edge (i j : Fin n) (hi : i< j) (d : sqDist (q i) (q j)=s^2) :
      ((q i).1-(q j).1)*((v i).1-(v j).1)+((q i).2-(q j).2)*((v i).2-(v j).2)=1 := by
    have he : isEdge q s (i,j) := ⟨hi,d⟩
    have h := congrFun hx (Sum.inr (i,j))
    simpa [v,edgeUnit,derivative,he] using h
  apply no_common_rise hq maximal v (fun i hi => wall (i,false) (by simpa [atWall] using hi))
      (fun i hi => wall (i,true) (by simpa [atWall] using hi))
  intro i j ne d
  rcases lt_or_gt_of_ne ne with hi|hi
  · linarith only [edge i j hi d]
  · have rev : sqDist (q j) (q i)=s^2 := by
      calc
        _ = sqDist (q i) (q j) := by unfold sqDist; ring
        _ = _ := d
    linarith only [edge j i hi rev]

def supported (q : Fin n → Point) (s : ℝ) : Option (Coordinate n) → Contact n → Prop
  | some a,t => incident q s a t
  | none,.inl _ => False
  | none,.inr e => isEdge q s e

/-- One distinct contact for each displacement coordinate, and one additional
    pair contact to obstruct increasing all active distances at once. -/
theorem exists_extra_contact {s : ℝ} {p : Fin n → Point} (hp : FourSideFeasible n s p)
    (maximal : ∀ r : Fin n → Point, (∀ i, 0≤ (r i).1 ∧ (r i).1≤1 ∧ 0≤ (r i).2 ∧ (r i).2≤1) →
      ∃ i j, i≠j ∧ sqDist (r i) (r j)≤ s^2) :
    ∃ q, FourSideFeasible n s q ∧ ∃ f : Option (Coordinate n) → Contact n,
      Function.Injective f ∧ ∀ a, supported q s a (f a) := by
  classical
  obtain ⟨q,hq,inj⟩ := exists_injective_derivative hp
  let rows (a : Option (Coordinate n)) := Finset.univ.filter (supported q s a)
  have mem (a : Option (Coordinate n)) (t : Contact n) : t∈rows a ↔ supported q s a t := by simp [rows]
  let A := augment (derivative q s) (edgeUnit q s)
  have inject : Function.Injective A := augment_injective _ _ inj (edgeUnit_not_attained hq maximal)
  obtain ⟨f,hf,hm⟩ := CirclePackingContactMatching.distinct_rows A inject rows (by
    intro x t hx
    rcases t with b | ⟨i,j⟩
    · by_cases active : atWall q b
      · have hz := hx (some b) ((mem _ _).mpr (show supported q s (some b) (.inl b) from ⟨rfl,active⟩))
        simp [A,augment,derivative,edgeUnit,active,hz]
      · simp [A,augment,derivative,edgeUnit,active]
    · by_cases active : isEdge q s (i,j)
      · have hnone := hx none ((mem _ _).mpr active)
        have left (b : Bool) := hx (some (i,b)) ((mem _ _).mpr (show supported q s (some (i,b)) (.inr (i,j)) from ⟨Or.inl rfl,active⟩))
        have right (b : Bool) := hx (some (j,b)) ((mem _ _).mpr (show supported q s (some (j,b)) (.inr (i,j)) from ⟨Or.inr rfl,active⟩))
        simp [A,augment,derivative,edgeUnit,active,left,right,hnone]
      · simp [A,augment,derivative,edgeUnit,active])
  exact ⟨q,hq,f,hf,fun a => (mem _ _).mp (hm a)⟩
end CirclePackingConstants.ContactRank
theorem solution (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (p : Fin n → CirclePackingConstants.Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1)
    (hs : ∀ i j, i ≠ j → s^2 ≤ CirclePackingConstants.sqDist (p i) (p j))
    (maximum : ∀ u : Fin n → CirclePackingConstants.Point,
      (∀ i, 0 ≤ (u i).1 ∧ (u i).1 ≤ 1 ∧ 0 ≤ (u i).2 ∧ (u i).2 ≤ 1) →
      ∃ i j, i ≠ j ∧ CirclePackingConstants.sqDist (u i) (u j) ≤ s^2) :
    ∃ q : Fin n → CirclePackingConstants.Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1=0) ∧ (∃ i, (q i).1=1) ∧ (∃ i, (q i).2=0) ∧ (∃ i, (q i).2=1) ∧
      (∀ i j, i ≠ j → s^2 ≤ CirclePackingConstants.sqDist (q i) (q j)) ∧
      ∃ i j : Fin n, i< j ∧ CirclePackingConstants.sqDist (q i) (q j)=s^2 ∧
      ∃ f : (Fin n × Bool) → (Fin n × Bool) ⊕ (Fin n × Fin n),
        Function.Injective f ∧ (∀ a, f a ≠ Sum.inr (i,j)) ∧
        ∀ a, match f a with
          | .inl b => a=b ∧ ((if b.2 then (q b.1).2 else (q b.1).1)=0 ∨ (if b.2 then (q b.1).2 else (q b.1).1)=1)
          | .inr e => (a.1=e.1 ∨ a.1=e.2) ∧ e.1< e.2 ∧ CirclePackingConstants.sqDist (q e.1) (q e.2)=s^2 := by
  obtain ⟨b,hb,xl,xr,yb,yt,d⟩ := CirclePackingConstants.touch_four_sides n hn p hp
  have feas : CirclePackingConstants.FourSideFeasible n s b := ⟨hb,xl,xr,yb,yt,fun i j h => (hs i j h).trans (d i j)⟩
  obtain ⟨q,hq,f,inject,assign⟩ := CirclePackingConstants.ContactRank.exists_extra_contact feas maximum
  have extra := assign none
  cases he : f none with
  | inl wall => simp [he,CirclePackingConstants.ContactRank.supported] at extra
  | inr e =>
    have active : e.1< e.2 ∧ CirclePackingConstants.sqDist (q e.1) (q e.2)=s^2 := by
      simpa [he,CirclePackingConstants.ContactRank.supported,CirclePackingConstants.ContactRank.isEdge] using extra
    refine ⟨q,hq.box,hq.left,hq.right,hq.bottom,hq.top,hq.separated,e.1,e.2,active.1,active.2,
      fun a => f (some a),fun _ _ eq => Option.some.inj (inject eq),?_,?_⟩
    · intro a eq
      have impossible : some a = none := inject (eq.trans he.symm)
      cases impossible
    · intro a
      have prop := assign (some a)
      cases he' : f (some a) with
      | inl b => simpa [he',CirclePackingConstants.ContactRank.supported,CirclePackingConstants.ContactRank.incident,CirclePackingConstants.ContactRank.atWall] using prop
      | inr ij => simpa [he',CirclePackingConstants.ContactRank.supported,CirclePackingConstants.ContactRank.incident,CirclePackingConstants.ContactRank.isEdge] using prop

-- Prove2me | solution 1 for SharedOffsetBox.breakpoint_joint_directed_difference_maximum
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T15:03:14.529876+00:00
-- url     : https://prove2.me/submissions/ed6f076f-9af3-4073-b5bb-81616e6767af

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset

private theorem aggregate {n m : ℕ} (u v : Fin m → Fin n) (lam : Fin m → ℝ) (w : Fin n → ℝ) :
    (∑ j, lam j*(w (u j)-w (v j))) = ∑ i, (∑ j, ((if u j=i then lam j else 0)-(if v j=i then lam j else 0)))*w i := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [sub_mul,Finset.sum_sub_distrib,ite_mul,mul_sub]

private theorem between (S : Finset ℝ) {a x b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ Set.Icc a b) :
    ∃ l ∈ S, ∃ r ∈ S, a ≤ l ∧ l ≤ x ∧ x ≤ r ∧ r ≤ b ∧ ∀ z ∈ S, z ≤ l ∨ r ≤ z := by
  classical
  let L := S.filter (· ≤ x);let U := S.filter (x ≤ ·)
  have hL : a ∈ L := Finset.mem_filter.mpr ⟨ha,hx.1⟩
  have hU : b ∈ U := Finset.mem_filter.mpr ⟨hb,hx.2⟩
  let l := L.max' ⟨a,hL⟩;let r := U.min' ⟨b,hU⟩
  have ml : l ∈ S ∧ l ≤ x := Finset.mem_filter.mp (L.max'_mem ⟨a,hL⟩)
  have mr : r ∈ S ∧ x ≤ r := Finset.mem_filter.mp (U.min'_mem ⟨b,hU⟩)
  refine ⟨l,ml.1,r,mr.1,L.le_max' a hL,ml.2,mr.2,U.min'_le b hU,?_⟩
  intro z hz
  rcases le_total z x with h|h
  · exact Or.inl (L.le_max' z (Finset.mem_filter.mpr ⟨hz,h⟩))
  · exact Or.inr (U.min'_le z (Finset.mem_filter.mpr ⟨hz,h⟩))

private theorem interpolate (c v u l x r : ℝ) (hl : l ≤ x) (hr : x ≤ r)
    (hz : (if 0 ≤ c then u-1 else v) ≤ l ∨ r ≤ (if 0 ≤ c then u-1 else v)) :
    let w := fun t => if 0 ≤ c then min 1 (u-t) else max 0 (v-t)
    (r-l)*(c*w x) = (r-x)*(c*w l)+(x-l)*(c*w r) := by
  dsimp only
  by_cases hc : 0 ≤ c
  · simp only [if_pos hc] at *
    rcases hz with h|h
    · rw [min_eq_right (by linarith),min_eq_right (by linarith),min_eq_right (by linarith)];ring
    · rw [min_eq_left (by linarith),min_eq_left (by linarith),min_eq_left (by linarith)];ring
  · simp only [if_neg hc] at *
    rcases hz with h|h
    · rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)];ring
    · rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)];ring

theorem solution :
  ∀ (n m : ℕ) (src dst : Fin m → Fin n) (weight : Fin m → ℝ) (lo hi : Fin n → ℝ)
    (a b : ℝ), a ≤ b → (∀ t ∈ Set.Icc a b, ∀ i, max 0 (lo i-t) ≤ min 1 (hi i-t)) →
    let c := fun i => ∑ j, ((if src j = i then weight j else 0) - (if dst j = i then weight j else 0))
    let W := fun t i => if 0 ≤ c i then min 1 (hi i-t) else max 0 (lo i-t)
    let θ := fun i => if 0 ≤ c i then hi i-1 else lo i
    ∃ t ∈ Set.Icc a b, (t = a ∨ t = b ∨ ∃ i, t = θ i) ∧
      (∀ i, max 0 (lo i-t) ≤ W t i ∧ W t i ≤ min 1 (hi i-t)) ∧
      (∑ j, weight j*(W t (src j)-W t (dst j))) = ∑ i, c i*W t i ∧
      ∀ s ∈ Set.Icc a b, ∀ w : Fin n → ℝ,
        (∀ i, max 0 (lo i-s) ≤ w i ∧ w i ≤ min 1 (hi i-s)) →
        (∑ j, weight j*(w (src j)-w (dst j))) ≤ ∑ j, weight j*(W t (src j)-W t (dst j)) := by
  intro n m u v lam lo hi a b hab feasible
  classical
  let c := fun i => ∑ j, ((if u j=i then lam j else 0)-(if v j=i then lam j else 0))
  let W := fun (t : ℝ) i => if 0 ≤ c i then min 1 (hi i-t) else max 0 (lo i-t)
  let th := fun i => if 0 ≤ c i then hi i-1 else lo i
  let S := insert a (insert b (Finset.univ.image th))
  let I := S.filter fun t => t ∈ Set.Icc a b
  let F := fun t => ∑ i, c i * W t i
  have HA : a ∈ S := by simp [S]
  have HB : b ∈ S := by simp [S]
  have hI : I.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨HA,le_rfl,hab⟩⟩
  obtain ⟨t,ht,win⟩ := I.exists_max_image F hI
  obtain ⟨htS,htab⟩ := Finset.mem_filter.mp ht
  refine ⟨t,htab,?_,?_,aggregate u v lam (W t),?_⟩
  · change t = a ∨ t = b ∨ ∃ i, t = th i
    simpa [S,eq_comm] using htS
  · intro i
    change max 0 (lo i-t) ≤ W t i ∧ W t i ≤ min 1 (hi i-t)
    by_cases hc : 0 ≤ c i <;> simpa [W,hc] using feasible t htab i
  · intro x hx w hw
    rw [aggregate u v lam w,aggregate u v lam (W t)]
    change (∑ i, c i*w i) ≤ F t
    have box : (∑ i, c i*w i) ≤ F x := by
      apply Finset.sum_le_sum;intro i _
      by_cases hc : 0 ≤ c i
      · simpa only [W,if_pos hc] using mul_le_mul_of_nonneg_left (hw i).2 hc
      · simpa only [W,if_neg hc] using mul_le_mul_of_nonpos_left (hw i).1 (le_of_not_ge hc)
    apply le_trans box
    obtain ⟨l,ml,r,mr,al,lx,xr,rb,gap⟩ := between S HA HB hx
    have left := win l (Finset.mem_filter.mpr ⟨ml,al,lx.trans hx.2⟩)
    have right := win r (Finset.mem_filter.mpr ⟨mr,hx.1.trans xr,rb⟩)
    rcases lx.eq_or_lt with rfl|lt; · exact left
    rcases xr.eq_or_lt with rfl|rt; · exact right
    have eqn : (r-l)*F x=(r-x)*F l+(x-l)*F r := by
      simp only [F,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      exact interpolate (c i) (lo i) (hi i) l x r lx xr (gap (th i) (by simp [S]))
    by_contra! bad
    nlinarith only [eqn,mul_pos (sub_pos.mpr rt) (sub_pos.mpr (left.trans_lt bad)),
      mul_pos (sub_pos.mpr lt) (sub_pos.mpr (right.trans_lt bad))]

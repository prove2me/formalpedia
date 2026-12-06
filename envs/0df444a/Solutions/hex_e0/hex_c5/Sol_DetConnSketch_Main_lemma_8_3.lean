-- Prove2me | solution 1 for DetConnSketch.Main.lemma_8_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:04:48.410479+00:00
-- url     : https://prove2.me/submissions/2bcf6ad8-2df0-4498-b7c3-3660e3993597

import Mathlib
import Definitions.hex_36.hex_0e.Def_DetConnSketch_Main_UniversalGraph
import Definitions.hex_1a.hex_9e.Def_DetConnSketch_Main_TwoLift

set_option autoImplicit false

namespace DCS83
open DetConnSketch.Main

lemma reach_inv {V : Type} (G : SimpleGraph V) (f : V → ZMod 2)
    (hf : ∀ p q, G.Adj p q → f p = f q) {p q : V} (h : G.Reachable p q) : f p = f q := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- Where `x` and `y` differ, `x + b ≤ y + b` forces `x = b` there. -/
lemma eq_b {u v c : ZMod 2} (hne : u ≠ v) (hle : (u + c).val ≤ (v + c).val) : u = c := by
  revert hne hle; revert u v c; decide

lemma zm1 : ∀ t r s : ZMod 2, t + r = t + (r + s) + s := by decide

lemma zm2 : ∀ u v r s : ZMod 2, u ≠ v → u = r + s → v = r + s + 1 := by decide

lemma zm3 : ∀ r s : ZMod 2, 0 + r = 0 + (r + s + 1) + s → False := by decide

lemma lift_adj {k : ℕ} (x : EdgeLabel k) (p q : LiftVertex k) :
    (lift x).Adj p q ↔ p ≠ q ∧
      ((∃ i j : Fin k, ∃ t : ZMod 2, p = (Sum.inl i, t) ∧ q = (Sum.inr j, t + x i j)) ∨
       (∃ i j : Fin k, ∃ t : ZMod 2, q = (Sum.inl i, t) ∧ p = (Sum.inr j, t + x i j))) := by
  unfold lift
  rw [SimpleGraph.fromRel_adj]

theorem main (k : ℕ) (x y b : EdgeLabel k) (hxy : x ≠ y) (hb : b ∈ cutSpace k)
    (hle : ∀ i j, ((x + b) i j).val ≤ ((y + b) i j).val) :
    (universalGraph (LiftVertex k)).Adj (lift x) (lift y) := by
  obtain ⟨a, ha⟩ := hb
  let f : LiftVertex k → ZMod 2 := fun p => p.2 + a p.1
  -- `f` is invariant along the edges of `L_x \ L_y`
  have hinv : ∀ p q, (lift x \ lift y).Adj p q → f p = f q := by
    intro p q hpq
    rw [SimpleGraph.sdiff_adj] at hpq
    obtain ⟨hx, hny⟩ := hpq
    have hxy' : ∀ i j t, (Sum.inl i, t) ≠ ((Sum.inr j, t + x i j) : LiftVertex k) →
        ¬ (lift y).Adj (Sum.inl i, t) (Sum.inr j, t + x i j) → x i j = b i j := by
      intro i j t hne hn
      by_contra hc
      have hne' : x i j ≠ y i j := by
        intro he
        apply hn
        rw [lift_adj]
        exact ⟨hne, Or.inl ⟨i, j, t, rfl, by rw [he]⟩⟩
      exact hc (eq_b hne' (by simpa using hle i j))
    rw [lift_adj] at hx
    obtain ⟨hne, ⟨i, j, t, rfl, rfl⟩ | ⟨i, j, t, rfl, rfl⟩⟩ := hx
    · have h := hxy' i j t hne hny
      simp only [f]
      rw [h, ha i j]
      exact zm1 _ _ _
    · have h := hxy' i j t hne.symm (fun h' => hny h'.symm)
      simp only [f]
      rw [h, ha i j]
      exact (zm1 _ _ _).symm
  -- a pair where `x` and `y` differ
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  have hxb : x i j = b i j := eq_b hj (by simpa using hle i j)
  let p : LiftVertex k := (Sum.inl i, 0)
  let q : LiftVertex k := (Sum.inr j, 0 + y i j)
  have hpq : p ≠ q := by simp [p, q]
  have hadj : (lift y \ lift x).Adj p q := by
    rw [SimpleGraph.sdiff_adj]
    refine ⟨(lift_adj y p q).2 ⟨hpq, Or.inl ⟨i, j, 0, rfl, rfl⟩⟩, ?_⟩
    rw [lift_adj]
    rintro ⟨-, ⟨i', j', t', h1, h2⟩ | ⟨i', j', t', h1, h2⟩⟩
    · simp only [p, q, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      exact hj (by simpa using h2.symm)
    · simp [q] at h1
  have hnr : ¬ (lift x \ lift y).Reachable p q := by
    intro hr
    have := reach_inv _ f hinv hr
    simp only [f, p, q] at this
    rw [ha i j] at hxb
    have hyv : y i j = a (Sum.inl i) + a (Sum.inr j) + 1 := zm2 _ _ _ _ hj hxb
    rw [hyv] at this
    exact zm3 _ _ this
  refine ⟨?_, ?_⟩
  · intro he
    apply hnr
    rw [he, sdiff_self] at hadj
    exact absurd hadj (by simp)
  · intro he
    apply hnr
    rw [he]
    exact hadj.reachable

end DCS83

open DetConnSketch.Main in
theorem solution (k : ℕ) (x y b : EdgeLabel k) (hxy : x ≠ y) (hb : b ∈ cutSpace k)
    (hle : ∀ i j, ((x + b) i j).val ≤ ((y + b) i j).val) :
    (universalGraph (LiftVertex k)).Adj (lift x) (lift y) :=
  DCS83.main k x y b hxy hb hle

#print axioms solution

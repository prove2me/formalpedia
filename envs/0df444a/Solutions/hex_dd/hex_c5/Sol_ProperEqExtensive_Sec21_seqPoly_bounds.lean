-- Prove2me | solution 1 for ProperEqExtensive.Sec21.seqPoly_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:38:50.280108+00:00
-- url     : https://prove2.me/submissions/6725937f-29fd-4081-a60b-ca6ae4094e83

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Classical

namespace ProperEqExtensive
namespace L41a

variable (T : TFDP)

theorem l41a_mem_acts {j : Fin T.k} {σ : Fin T.m} : σ ∈ T.acts j ↔ T.dec σ = some j := by
  simp [TFDP.acts]

theorem l41a_anc_depth_le {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (T.depth_lt _ j hj).le

theorem l41a_anc_child {c σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    T.Anc c σ ↔ c = σ ∨ T.Anc c (T.parent j) := by
  constructor
  · intro hc
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hc with h1 | ⟨d, hd, j', hj', rfl⟩
    · exact Or.inl h1.symm
    · rw [h] at hj'
      cases hj'
      exact Or.inr hd
  · rintro (rfl | hc)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hc ⟨j, h, rfl⟩

theorem l41a_anc_root' {c : Fin T.m} (h : T.Anc c T.root) : c = T.root := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, _, j', hj', _⟩
  · exact h1.symm
  · have := (T.dec_eq_none_iff T.root).2 rfl
    rw [this] at hj'
    cases hj'

theorem l41a_anc_lt {a b : Fin T.m} (h : T.Anc a b) (hne : a ≠ b) : T.depth a < T.depth b := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact (l41a_anc_depth_le T hd).trans_lt (T.depth_lt _ j' hj')

theorem l41a_anc_total {a b τ : Fin T.m} (h1 : T.Anc a τ) (h2 : T.Anc b τ) :
    T.Anc a b ∨ T.Anc b a := by
  revert h2
  induction h1 with
  | refl => intro h2; exact Or.inr h2
  | @tail c d hac hcd ih =>
    intro h2
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h2 with h3 | ⟨e, he, j', hj', rfl⟩
    · subst h3
      exact Or.inl (Relation.ReflTransGen.tail hac hcd)
    · obtain ⟨j, hj, rfl⟩ := hcd
      rw [hj] at hj'
      cases hj'
      exact ih he

theorem l41a_not_anc_parent {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    ¬ T.Anc b (T.parent j) := by
  intro h
  have := l41a_anc_depth_le T h
  have := T.depth_lt b j ((l41a_mem_acts T).1 hb)
  omega

theorem l41a_act_unique {j : Fin T.k} {a b τ : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (h1 : T.Anc a τ) (h2 : T.Anc b τ) : a = b := by
  have key : ∀ a b, a ∈ T.acts j → b ∈ T.acts j → T.Anc a b → a = b := by
    intro a b ha hb h
    rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
    · exact h
    · exact absurd h (l41a_not_anc_parent T ha)
  rcases l41a_anc_total T h1 h2 with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm

theorem l41a_anc_root (τ : Fin T.m) : T.Anc T.root τ := by
  match h : T.dec τ with
  | none =>
    rw [(T.dec_eq_none_iff τ).1 h]
    exact Relation.ReflTransGen.refl
  | some j => exact Relation.ReflTransGen.tail (l41a_anc_root (T.parent j)) ⟨j, h, rfl⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_depth_root_lt {τ : Fin T.m} (h : τ ≠ T.root) : T.depth T.root < T.depth τ :=
  l41a_anc_lt T (l41a_anc_root T τ) (Ne.symm h)

/-! sequence-form facts -/

theorem l41a_le_parent {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : x τ ≤ x (T.parent j) := by
  rw [hx.2.1 j]
  exact Finset.single_le_sum (fun i _ => hx.2.2 i) ((l41a_mem_acts T).2 h)

theorem l41a_le_anc {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {b τ : Fin T.m} (h : T.Anc b τ) :
    x τ ≤ x b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (l41a_le_parent T hx hj).trans ih

theorem l41a_le_one {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (τ : Fin T.m) : x τ ≤ 1 := by
  have := l41a_le_anc T hx (l41a_anc_root T τ)
  rwa [hx.1] at this


end L41a
end ProperEqExtensive

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem seqPoly_bounds' (T : TFDP) (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) :
    (∀ σ, 0 ≤ x σ ∧ x σ ≤ 1) ∧ ∀ b τ, T.Anc b τ → x τ ≤ x b :=
  ⟨fun σ => ⟨hx.2.2 σ, L41a.l41a_le_one T hx σ⟩, fun _ _ h => L41a.l41a_le_anc T hx h⟩

end ProperEqExtensive.Sec21

open ProperEqExtensive in
theorem solution (T : TFDP) (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) :
    (∀ σ, 0 ≤ x σ ∧ x σ ≤ 1) ∧ ∀ b τ, T.Anc b τ → x τ ≤ x b :=
  ProperEqExtensive.Sec21.seqPoly_bounds' T x hx

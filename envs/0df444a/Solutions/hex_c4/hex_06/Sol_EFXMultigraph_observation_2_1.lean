-- Prove2me | solution 1 for EFXMultigraph.observation_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:01:10.174959+00:00
-- url     : https://prove2.me/submissions/e21dd351-b04c-493e-8d66-654325eb860d

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model

set_option autoImplicit false


namespace EFXMultigraph
namespace PkgA

section Cancel
variable {G : Type*} [DecidableEq G]

theorem canc_union {v : Finset G → ℝ} (hc : IsCancelable v) {S T : Finset G} (hST : v S ≤ v T) :
    ∀ U : Finset G, Disjoint U (S ∪ T) → v (S ∪ U) ≤ v (T ∪ U) := by
  intro U
  refine Finset.induction_on U ?_ ?_
  · intro _; simpa using hST
  · intro a U ha ih hU
    have hU' : Disjoint U (S ∪ T) := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hU
    have h1 := ih hU'
    have haST : a ∉ S ∪ T := fun h => Finset.disjoint_left.mp hU (Finset.mem_insert_self _ _) h
    have hnot : a ∉ (S ∪ U) ∪ (T ∪ U) := by
      simp only [Finset.mem_union, not_or] at haST ⊢
      exact ⟨⟨haST.1, ha⟩, haST.2, ha⟩
    rw [Finset.union_insert, Finset.union_insert]
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    exact absurd (hc (S ∪ U) (T ∪ U) a hnot hlt) (not_lt.mpr h1)

theorem canc_strict {v : Finset G → ℝ} (hc : IsCancelable v) {S T U : Finset G}
    (hU : Disjoint U (S ∪ T)) (h : v (S ∪ U) < v (T ∪ U)) : v S < v T := by
  by_contra h'
  have h' := le_of_not_gt h'
  have := canc_union hc h' U (by rw [Finset.union_comm]; exact hU)
  linarith

theorem exch {v : Finset G → ℝ} (hc : IsCancelable v) {a b : G} {U : Finset G}
    (hab : v {a} ≤ v {b}) (ha : a ∉ U) (hb : b ∉ U) : v (insert a U) ≤ v (insert b U) := by
  have hd : Disjoint U ({a} ∪ {b}) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact ha hx
    · exact hb hx
  have := canc_union hc hab U hd
  rw [Finset.insert_eq a U, Finset.insert_eq b U]
  exact this

/-- removing the larger of two goods gives no more value -/
theorem exch_erase {v : Finset G → ℝ} (hc : IsCancelable v) {a b : G} {A : Finset G}
    (hab : v {a} ≤ v {b}) (ha : a ∈ A) (hb : b ∈ A) : v (A.erase b) ≤ v (A.erase a) := by
  by_cases h : a = b
  · subst h; exact le_rfl
  have e1 : A.erase b = insert a ((A.erase a).erase b) := by
    rw [Finset.erase_right_comm, Finset.insert_erase]
    exact Finset.mem_erase.mpr ⟨h, ha⟩
  have e2 : A.erase a = insert b ((A.erase a).erase b) := by
    rw [Finset.insert_erase]
    exact Finset.mem_erase.mpr ⟨Ne.symm h, hb⟩
  calc v (A.erase b) = v (insert a ((A.erase a).erase b)) := congrArg v e1
    _ ≤ v (insert b ((A.erase a).erase b)) := exch hc hab (by simp) (by simp)
    _ = v (A.erase a) := congrArg v e2.symm

/-- no two partitions of the same set with both parts strictly better -/
theorem no_strict_dom {v : Finset G → ℝ} (hc : IsCancelable v) {A₁ A₂ B₁ B₂ : Finset G}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (hsame : A₁ ∪ A₂ = B₁ ∪ B₂) :
    ¬ (v B₁ < v A₁ ∧ v B₂ < v A₂) := by
  rintro ⟨h1, h2⟩
  have memA : ∀ x, x ∈ B₁ ∪ B₂ → x ∈ A₁ ∨ x ∈ A₂ := by
    intro x hx; rw [← hsame] at hx; exact Finset.mem_union.mp hx
  have memB : ∀ x, x ∈ A₁ ∪ A₂ → x ∈ B₁ ∨ x ∈ B₂ := by
    intro x hx; rw [hsame] at hx; exact Finset.mem_union.mp hx
  set a := A₁ ∩ B₁
  set b := A₁ ∩ B₂
  set c := A₂ ∩ B₁
  set d := A₂ ∩ B₂
  have eB1 : B₁ = c ∪ a := by
    ext x; simp only [c, a, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memA x (Finset.mem_union_left _ hx) with h | h <;> tauto
    · tauto
  have eA1 : A₁ = b ∪ a := by
    ext x; simp only [b, a, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memB x (Finset.mem_union_left _ hx) with h | h <;> tauto
    · tauto
  have eB2 : B₂ = b ∪ d := by
    ext x; simp only [b, d, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memA x (Finset.mem_union_right _ hx) with h | h <;> tauto
    · tauto
  have eA2 : A₂ = c ∪ d := by
    ext x; simp only [c, d, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memB x (Finset.mem_union_right _ hx) with h | h <;> tauto
    · tauto
  have dA := Finset.disjoint_left.mp hA
  have dB := Finset.disjoint_left.mp hB
  have hcb : v c < v b := by
    rw [eB1, eA1] at h1
    refine canc_strict hc ?_ h1
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [a, b, c, Finset.mem_union, Finset.mem_inter] at hx hx'
    rcases hx' with h | h
    · exact dA hx.1 h.1
    · exact dB hx.2 h.2
  have hbc : v b < v c := by
    rw [eB2, eA2] at h2
    have h2' : v (b ∪ d) < v (c ∪ d) := h2
    refine canc_strict hc ?_ h2'
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [b, c, d, Finset.mem_union, Finset.mem_inter] at hx hx'
    rcases hx' with h | h
    · exact dA h.1 hx.1
    · exact dB h.2 hx.2
  linarith

theorem real_one (a1 a2 b1 b2 : ℝ) (h1 : ¬ (b1 < a1 ∧ b2 < a2)) (h2 : ¬ (b1 < a2 ∧ b2 < a1)) :
    min b1 b2 < min a1 a2 → max a1 a2 ≤ max b1 b2 := by
  intro h
  by_contra hc
  have hc := lt_of_not_ge hc
  rcases min_lt_iff.mp h with hb | hb <;> rw [lt_min_iff] at hb <;>
    rcases max_choice a1 a2 with hm | hm <;> rw [hm] at hc <;> rw [max_lt_iff] at hc
  · exact h2 ⟨hb.2, hc.2⟩
  · exact h1 ⟨hb.1, hc.2⟩
  · exact h1 ⟨hc.1, hb.2⟩
  · exact h2 ⟨hc.1, hb.1⟩

theorem lemmaA4_core {v : Finset G → ℝ} (hc : IsCancelable v) (A₁ A₂ B₁ B₂ : Finset G)
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (hsame : A₁ ∪ A₂ = B₁ ∪ B₂) :
    (min (v B₁) (v B₂) < min (v A₁) (v A₂) → max (v A₁) (v A₂) ≤ max (v B₁) (v B₂)) ∧
    (|v B₁ - v B₂| ≤ |v A₁ - v A₂| →
      min (v A₁) (v A₂) ≤ min (v B₁) (v B₂) ∧ max (v B₁) (v B₂) ≤ max (v A₁) (v A₂)) := by
  have n1 := no_strict_dom hc hA hB hsame
  have n2 := no_strict_dom hc hA.symm hB (by rw [Finset.union_comm]; exact hsame)
  have n3 := no_strict_dom hc hB hA hsame.symm
  have n4 := no_strict_dom hc hB.symm hA (by rw [Finset.union_comm]; exact hsame.symm)
  have r1 := real_one (v A₁) (v A₂) (v B₁) (v B₂) n1 n2
  have r2 := real_one (v B₁) (v B₂) (v A₁) (v A₂) n3 n4
  refine ⟨r1, fun h => ?_⟩
  have h : max (v B₁) (v B₂) - min (v B₁) (v B₂) ≤ max (v A₁) (v A₂) - min (v A₁) (v A₂) := by
    rw [max_sub_min_eq_abs, max_sub_min_eq_abs, abs_sub_comm (v B₂), abs_sub_comm (v A₂)]; exact h
  have m1 : min (v A₁) (v A₂) ≤ min (v B₁) (v B₂) := by
    by_contra hc'
    have hc' := lt_of_not_ge hc'
    have := r1 hc'
    linarith
  refine ⟨m1, ?_⟩
  rcases lt_or_eq_of_le m1 with hl | he
  · exact r2 hl
  · linarith

end Cancel

end PkgA
end EFXMultigraph

open EFXMultigraph in
theorem solution {n m : ℕ} (F : FairDivisionInstance n m) (i : Fin n)
    (hi : IsCancelable (F.v i)) (S T Q R : Finset (Fin m))
    (hST : F.v i S ≤ F.v i T) (hQR : F.v i Q ≤ F.v i R) (hdisj : Disjoint (S ∪ T) (Q ∪ R)) :
    F.v i (S ∪ Q) ≤ F.v i (T ∪ R) := by
  have h1 := PkgA.canc_union hi hST Q
    (Finset.disjoint_of_subset_left Finset.subset_union_left hdisj.symm)
  have h2 := PkgA.canc_union hi hQR T
    (Finset.disjoint_of_subset_left Finset.subset_union_right hdisj)
  rw [Finset.union_comm Q T, Finset.union_comm R T] at h2
  exact h1.trans h2

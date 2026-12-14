-- Prove2me | solution 1 for MatSemiBurnside.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:36:36.636225+00:00
-- url     : https://prove2.me/submissions/19745076-c985-484b-85d1-6d8f89ce369d

import Mathlib
import Definitions.hex_7d.hex_4d.Def_MatSemiBurnside_IsProdRepr
import Definitions.hex_f7.hex_48.Def_MatSemiBurnside_minRank
set_option autoImplicit false

open MatSemiBurnside

namespace P2M_c94a024a

variable {d : ℕ} {X : Finset (Matrix (Fin d) (Fin d) ℚ)}
    {c : Con (Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)))}

lemma prod_mem_closure (l : List (Matrix (Fin d) (Fin d) ℚ)) (hne : l ≠ []) (hX : ∀ x ∈ l, x ∈ X) :
    l.prod ∈ Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha : a ∈ Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)) :=
      Subsemigroup.subset_closure (by simpa using hX a (by simp))
    rw [List.prod_cons]
    by_cases ht : t = []
    · subst ht
      simpa using ha
    · exact Subsemigroup.mul_mem _ ha (ih ht (fun x hx => hX x (by simp [hx])))

lemma exists_repr (l : List (Matrix (Fin d) (Fin d) ℚ)) (hne : l ≠ []) (hX : ∀ x ∈ l, x ∈ X) :
    ∃ q, IsProdRepr X c l q :=
  ⟨_, hne, hX, prod_mem_closure l hne hX, rfl⟩

lemma repr_unique {l : List (Matrix (Fin d) (Fin d) ℚ)} {q q' : c.Quotient}
    (h : IsProdRepr X c l q) (h' : IsProdRepr X c l q') : q = q' := by
  obtain ⟨_, _, h1, rfl⟩ := h
  obtain ⟨_, _, h2, rfl⟩ := h'
  rfl

lemma repr_append {u v : List (Matrix (Fin d) (Fin d) ℚ)} {qu qv : c.Quotient}
    (hu : IsProdRepr X c u qu) (hv : IsProdRepr X c v qv) :
    IsProdRepr X c (u ++ v) (qu * qv) := by
  obtain ⟨hune, huX, hu1, rfl⟩ := hu
  obtain ⟨hvne, hvX, hv1, rfl⟩ := hv
  have hmem : (u ++ v).prod ∈ Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)) := by
    rw [List.prod_append]; exact Subsemigroup.mul_mem _ hu1 hv1
  refine ⟨by simp [hune], ?_, hmem, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact huX x h
    · exact hvX x h
  · rw [← Con.coe_mul]
    congr 1
    apply Subtype.ext
    simp [List.prod_append]

lemma minRank_nonempty (q : c.Quotient) :
    {k : ℕ | ∃ a : Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)),
      (a : c.Quotient) = q ∧ (a : Matrix (Fin d) (Fin d) ℚ).rank = k}.Nonempty := by
  induction q using Con.induction_on with
  | H a => exact ⟨_, a, rfl, rfl⟩

lemma minRank_mul_le_left (qu qv : c.Quotient) : minRank c (qu * qv) ≤ minRank c qu := by
  obtain ⟨a, ha, hra⟩ := Nat.sInf_mem (minRank_nonempty (c := c) qu)
  induction qv using Con.induction_on with
  | H b =>
    have h1 : minRank c (qu * (b : c.Quotient)) ≤
        ((a * b : Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ))) :
          Matrix (Fin d) (Fin d) ℚ).rank :=
      Nat.sInf_le ⟨a * b, by rw [Con.coe_mul, ha], rfl⟩
    have h2 : ((a * b : Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ))) :
          Matrix (Fin d) (Fin d) ℚ).rank ≤ (a : Matrix (Fin d) (Fin d) ℚ).rank :=
      Matrix.rank_mul_le_left _ _
    exact h1.trans (h2.trans_eq hra)

lemma minRank_mul_le_right (qu qv : c.Quotient) : minRank c (qu * qv) ≤ minRank c qv := by
  obtain ⟨b, hb, hrb⟩ := Nat.sInf_mem (minRank_nonempty (c := c) qv)
  induction qu using Con.induction_on with
  | H a =>
    have h1 : minRank c ((a : c.Quotient) * qv) ≤
        ((a * b : Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ))) :
          Matrix (Fin d) (Fin d) ℚ).rank :=
      Nat.sInf_le ⟨a * b, by rw [Con.coe_mul, hb], rfl⟩
    have h2 : ((a * b : Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ))) :
          Matrix (Fin d) (Fin d) ℚ).rank ≤ (b : Matrix (Fin d) (Fin d) ℚ).rank :=
      Matrix.rank_mul_le_right _ _
    exact h1.trans (h2.trans_eq hrb)

theorem main (r : ℕ) (s : List (Matrix (Fin d) (Fin d) ℚ)) :
    ∀ y : List (Matrix (Fin d) (Fin d) ℚ),
      (y = [] ∨ ∃ q, IsProdRepr X c y q ∧ r < minRank c q) →
      (∀ x ∈ y ++ s, x ∈ X) →
      (∀ q, IsProdRepr X c (y ++ s) q → r ≤ minRank c q) →
      ∃ (ys : List (List (Matrix (Fin d) (Fin d) ℚ))) (cs : List (Matrix (Fin d) (Fin d) ℚ))
        (z : List (Matrix (Fin d) (Fin d) ℚ)),
        ys.length = cs.length ∧
        y ++ s = (List.zipWith (fun y x => y ++ [x]) ys cs).flatten ++ z ∧
        (∀ x ∈ cs, x ∈ X) ∧
        (∀ p ∈ ys.zip cs, ∃ q, IsProdRepr X c (p.1 ++ [p.2]) q ∧ minRank c q = r) ∧
        (∀ w ∈ z :: ys, w = [] ∨ ∃ q, IsProdRepr X c w q ∧ r < minRank c q) := by
  induction s with
  | nil =>
    intro y hy _ _
    refine ⟨[], [], y, rfl, by simp, by simp, by simp, ?_⟩
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact hy
  | cons a s ih =>
    intro y hy hX hge
    have hyaX : ∀ x ∈ y ++ [a], x ∈ X := fun x hx => hX x (by
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · simp only [List.mem_singleton] at h
        subst h
        simp)
    have hsX : ∀ x ∈ s, x ∈ X := fun x hx => hX x (by simp [hx])
    have hsplit : y ++ a :: s = (y ++ [a]) ++ s := by simp
    obtain ⟨q1, hq1⟩ := exists_repr (c := c) (y ++ [a]) (by simp) hyaX
    have hq1ge : r ≤ minRank c q1 := by
      by_cases hs : s = []
      · subst hs
        exact hge q1 hq1
      · obtain ⟨qs, hqs⟩ := exists_repr (c := c) s hs hsX
        have h12 := repr_append hq1 hqs
        rw [← hsplit] at h12
        exact (hge _ h12).trans (minRank_mul_le_left _ _)
    rcases lt_or_eq_of_le hq1ge with hlt | heq
    · -- extend the pending segment
      obtain ⟨ys, cs, z, hlen, hcat, hcs, hpairs, hP⟩ :=
        ih (y ++ [a]) (Or.inr ⟨q1, hq1, hlt⟩) (by rw [← hsplit]; exact hX)
          (by rw [← hsplit]; exact hge)
      exact ⟨ys, cs, z, hlen, by rw [hsplit]; exact hcat, hcs, hpairs, hP⟩
    · -- cut here
      have hge' : ∀ q, IsProdRepr X c ([] ++ s) q → r ≤ minRank c q := by
        intro q hq
        rw [List.nil_append] at hq
        have h12 := repr_append hq1 hq
        rw [← hsplit] at h12
        exact (hge _ h12).trans (minRank_mul_le_right _ _)
      obtain ⟨ys, cs, z, hlen, hcat, hcs, hpairs, hP⟩ :=
        ih [] (Or.inl rfl) (by simpa using hsX) hge'
      refine ⟨y :: ys, a :: cs, z, by simp [hlen], ?_, ?_, ?_, ?_⟩
      · rw [List.nil_append] at hcat
        rw [hsplit, hcat]
        simp
      · intro x hx
        rcases List.mem_cons.mp hx with h | h
        · subst h
          exact hX x (by simp)
        · exact hcs x h
      · intro p hp
        rw [List.zip_cons_cons] at hp
        rcases List.mem_cons.mp hp with h | h
        · subst h
          exact ⟨q1, hq1, heq.symm⟩
        · exact hpairs p h
      · intro w hw
        rcases List.mem_cons.mp hw with h | h
        · exact hP w (by simp [h])
        · rcases List.mem_cons.mp h with h' | h'
          · subst h'
            exact hy
          · exact hP w (by simp [h'])

end P2M_c94a024a

theorem solution {d : ℕ} (hd : 0 < d) (X : Finset (Matrix (Fin d) (Fin d) ℚ)) (hX : X.Nonempty)
    (c : Con (Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)))) (l : List (Matrix (Fin d) (Fin d) ℚ)) (r : ℕ)
    (hl : ∃ q, IsProdRepr X c l q ∧ minRank c q = r) :
    ∃ (ys : List (List (Matrix (Fin d) (Fin d) ℚ))) (cs : List (Matrix (Fin d) (Fin d) ℚ)) (z : List (Matrix (Fin d) (Fin d) ℚ)),
      ys.length = cs.length ∧ 1 ≤ cs.length ∧
      l = (List.zipWith (fun y x => y ++ [x]) ys cs).flatten ++ z ∧
      (∀ x ∈ cs, x ∈ X) ∧
      (∀ p ∈ ys.zip cs, ∃ q, IsProdRepr X c (p.1 ++ [p.2]) q ∧ minRank c q = r) ∧
      (∀ y ∈ z :: ys, y = [] ∨ ∃ q, IsProdRepr X c y q ∧ r < minRank c q) := by
  obtain ⟨q0, hq0, hr⟩ := hl
  obtain ⟨ys, cs, z, hlen, hcat, hcs, hpairs, hP⟩ :=
    P2M_c94a024a.main (c := c) r l [] (Or.inl rfl) (by simpa using hq0.2.1) (by
      intro q hq
      rw [List.nil_append] at hq
      rw [P2M_c94a024a.repr_unique hq hq0, hr])
  rw [List.nil_append] at hcat
  refine ⟨ys, cs, z, hlen, ?_, hcat, hcs, hpairs, hP⟩
  by_contra hcon
  have hcs0 : cs = [] := List.length_eq_zero_iff.mp (by omega)
  have hys0 : ys = [] := List.length_eq_zero_iff.mp (by omega)
  subst hcs0
  subst hys0
  simp only [List.zipWith_nil_left, List.flatten_nil, List.nil_append] at hcat
  rcases hP z (by simp) with hz | ⟨q, hq, hlt⟩
  · exact hq0.1 (hcat.trans hz)
  · subst hcat
    rw [P2M_c94a024a.repr_unique hq hq0] at hlt
    omega

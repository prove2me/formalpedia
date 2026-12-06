-- Prove2me | solution 1 for DynSort.claims_6_7
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:54:45.824815+00:00
-- url     : https://prove2.me/submissions/a79f4346-c674-4418-89ed-5a6db115f071

import Mathlib
import Definitions.hex_7a.hex_ff.Def_DynSort_Inv

set_option autoImplicit false

namespace DS67
open DynSort

variable {α : Type}

lemma list_noholes (l : List (Option α)) (h : (l.filter Option.isNone).length = 0) :
    l = (l.filterMap id).map some := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | none => simp at h
    | some a =>
      simp only [List.filter_cons, Option.isNone_some, Bool.false_eq_true, if_false] at h
      simp only [List.filterMap_cons, List.map_cons]
      exact congrArg _ (ih h)

lemma list_size (l : List (Option α)) :
    l.length = (l.filterMap id).length + (l.filter Option.isNone).length := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    cases x <;> simp [List.filter_cons, List.filterMap_cons, ih] <;> omega

lemma flat_three (O1 T2 O2 O3 : Sec α) :
    (Sec.three O1 T2 O2 O3).flat = O1.flat ++ T2.flat ++ O2.flat ++ O3.flat := rfl

lemma stored_three (O1 T2 O2 O3 : Sec α) :
    (Sec.three O1 T2 O2 O3).stored = O1.stored ++ T2.stored ++ O2.stored ++ O3.stored := by
  simp [Sec.stored, flat_three, List.filterMap_append]

lemma holes_three (O1 T2 O2 O3 : Sec α) :
    (Sec.three O1 T2 O2 O3).holes = O1.holes + T2.holes + O2.holes + O3.holes := by
  simp [Sec.holes, flat_three, List.filter_append]; omega

lemma stored_single (O : Sec α) : (Sec.single O).stored = O.stored := rfl
lemma holes_single (O : Sec α) : (Sec.single O).holes = O.holes := rfl
lemma size_single (O : Sec α) : (Sec.single O).size = O.size := rfl

lemma size_eq (S : Sec α) : S.size = S.stored.length + S.holes := list_size S.flat

lemma ne_of_size {S : Sec α} (h0 : S.holes = 0) (h : 1 ≤ S.size) : S.stored ≠ [] := by
  intro he
  have := size_eq S
  rw [he, h0] at this
  simp at this
  omega

variable [LinearOrder α]

/-- Sizes of a `single` at any level. -/
lemma single_size (strict : Bool) (i : ℕ) (O : Sec α) (h : InvGen strict i (Sec.single O)) :
    ∃ L, i = L + 2 ∧ O.size ≤ 12 * 2 ^ (L + 1) := by
  match i, h with
  | L + 2, h => exact ⟨L, rfl, h.2⟩

lemma main : ∀ (S : Sec α) (i : ℕ), Inv i S → S.holes = 0 → S.stored ≠ [] →
    (∃ m, S.stored.head? = some m ∧ ∀ e ∈ S.stored, m ≤ e) ∧
      (∃ M, S.stored.getLast? = some M ∧ ∀ e ∈ S.stored, e ≤ M)
  | .leaf c, i, hS, _, hne => by
    match i, hS with
    | 1, hS =>
      have hP : (Sec.leaf c).stored.Pairwise (· < ·) := hS
      refine ⟨?_, ?_⟩
      · cases hl : (Sec.leaf c).stored with
        | nil => exact absurd hl hne
        | cons x r =>
          rw [hl] at hP
          refine ⟨x, rfl, fun e he => ?_⟩
          rcases List.mem_cons.1 he with rfl | he
          · exact le_rfl
          · exact (List.rel_of_pairwise_cons hP he).le
      · obtain ⟨M, hM⟩ := Option.ne_none_iff_exists'.1 (by
          rw [Ne, List.getLast?_eq_none_iff]; exact hne :
            (Sec.leaf c).stored.getLast? ≠ none)
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hM
        refine ⟨M, hM, fun e he => ?_⟩
        rw [hys] at hP he
        rw [List.pairwise_append] at hP
        rcases List.mem_append.1 he with he | he
        · exact (hP.2.2 e he M (by simp)).le
        · simp at he; rw [he]
  | .single O, i, hS, h0, hne => by
    obtain ⟨L, rfl, _⟩ := single_size true i O hS
    exact main O (L + 1) hS.1 h0 hne
  | .three O1 T2 O2 O3, i, hS, h0, _ => by
    match i, hS with
    | L + 2, hS =>
      obtain ⟨h1, hT, h2, h3, hst, _, hs1, _, hs3, _, l12, l2T, l23, hterm⟩ := hS
      rw [holes_three] at h0
      have h10 : O1.holes = 0 := by omega
      have h20 : O2.holes = 0 := by omega
      have h30 : O3.holes = 0 := by omega
      have hT0 : T2.holes = 0 := by omega
      have hpos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
      have ne1 : O1.stored ≠ [] := ne_of_size h10 (by omega)
      have ne3 : O3.stored ≠ [] := ne_of_size h30 (by omega)
      have ne2 : O2.stored ≠ [] := hst rfl
      obtain ⟨o2, ho2⟩ := List.exists_mem_of_ne_nil _ ne2
      obtain ⟨⟨m, hm, hmle⟩, -⟩ := main O1 (L + 1) h1 h10 ne1
      obtain ⟨-, ⟨M, hM, hMle⟩⟩ := main O3 (L + 1) h3 h30 ne3
      have hm1 : m ∈ O1.stored := List.mem_of_head? hm
      have hM3 : M ∈ O3.stored := List.mem_of_getLast? hM
      have ho2M : o2 < M := l23 o2 ho2 M hM3
      rw [stored_three]
      refine ⟨⟨m, ?_, ?_⟩, ⟨M, ?_, ?_⟩⟩
      · simp [List.head?_append, hm]
      · intro e he
        simp only [List.mem_append] at he
        rcases he with ((he | he) | he) | he
        · exact hmle e he
        · exact (l12 m hm1 o2 ho2).le.trans (l2T o2 ho2 e he).le
        · exact (l12 m hm1 e he).le
        · exact (l12 m hm1 o2 ho2).le.trans (l23 o2 ho2 e he).le
      · rw [List.getLast?_append, hM]; rfl
      · intro e he
        simp only [List.mem_append] at he
        rcases he with ((he | he) | he) | he
        · exact (l12 e he o2 ho2).le.trans ho2M.le
        · -- T2 below the max of O3
          match O3, h3, hterm, hs3, hMle, hM3 with
          | .leaf c, _, hterm, _, _, hM3 => exact (hterm e he M hM3).le
          | .single O, h3, _, hs3, _, _ =>
            obtain ⟨L', hL', hsz⟩ := single_size true (L + 1) O h3
            rw [size_single] at hs3
            have : L = L' + 1 := by omega
            subst this
            rw [pow_succ] at hs3 hsz
            omega
          | .three O1' T2' O2' O3', h3, hterm, _, hMle, _ =>
            match L, h3 with
            | L' + 1, h3 =>
              have ne2' : O2'.stored ≠ [] := h3.2.2.2.2.1 rfl
              obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ ne2'
              have hoM : o ≤ M := hMle o (by
                rw [stored_three]; simp [ho])
              exact (hterm.2 e he o ho).le.trans hoM
        · exact (l23 e he M hM3).le
        · exact hMle e he

end DS67

open DynSort in
theorem solution (i : ℕ) (S : Sec Elt) (hS : Inv i S) (h0 : S.holes = 0)
    (hne : S.stored ≠ []) :
    (∃ m, S.flat.head? = some (some m) ∧ ∀ e ∈ S.stored, m ≤ e) ∧
      (∃ M, S.flat.getLast? = some (some M) ∧ ∀ e ∈ S.stored, e ≤ M) := by
  have hflat : S.flat = S.stored.map some := DS67.list_noholes S.flat h0
  obtain ⟨⟨m, hm, hmle⟩, ⟨M, hM, hMle⟩⟩ := DS67.main S i hS h0 hne
  refine ⟨⟨m, ?_, hmle⟩, ⟨M, ?_, hMle⟩⟩
  · rw [hflat, List.head?_map, hm]; rfl
  · rw [hflat, List.getLast?_map, hM]; rfl

#print axioms solution

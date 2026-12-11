-- Prove2me | solution 1 for Ilic2026.star_remark
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:53:24.522671+00:00
-- url     : https://prove2.me/submissions/fcbdc414-57ed-45f8-95c0-5d6e69c23a30

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph Finset

namespace Ilic2026

theorem edgeFinset_star04 : (starGraph (0 : Fin 4)).edgeFinset = {s(0,1), s(0,2), s(0,3)} := by
  ext e
  simp only [mem_edgeFinset, mem_insert, mem_singleton]
  constructor
  · intro he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [mem_edgeSet, starGraph_adj] at he
      fin_cases u <;> fin_cases v <;> simp_all
  · intro he
    rcases he with rfl|rfl|rfl <;> simp [mem_edgeSet, starGraph_adj]

theorem dg_star0 : dg (starGraph (0 : Fin 4)) 0 = 3 := by
  have h : (starGraph (0 : Fin 4)).degree 0 = 3 := by decide
  simp [dg, SimpleGraph.degree, SimpleGraph.neighborFinset] at h ⊢; exact_mod_cast h

theorem dg_star_leaf (v : Fin 4) (hv : v ≠ 0) : dg (starGraph (0 : Fin 4)) v = 1 := by
  have h : (starGraph (0 : Fin 4)).degree v = 1 := by fin_cases v <;> simp_all <;> decide
  simp [dg, SimpleGraph.degree, SimpleGraph.neighborFinset] at h ⊢; exact_mod_cast h

theorem randic_star : randic (starGraph (0 : Fin 4)) = Real.sqrt 3 := by
  have hterm : ∀ e ∈ (starGraph (0 : Fin 4)).edgeFinset,
      Sym2.lift ⟨fun u v => 1 / Real.sqrt (dg (starGraph (0:Fin 4)) u * dg (starGraph (0:Fin 4)) v),
        fun u v => by simp only [mul_comm]⟩ e = 1 / Real.sqrt 3 := by
    intro e he
    rw [edgeFinset_star04] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · simp [dg_star0, dg_star_leaf 1 (by decide)]
    · simp [dg_star0, dg_star_leaf 2 (by decide)]
    · simp [dg_star0, dg_star_leaf 3 (by decide)]
  have hsum : randic (starGraph (0 : Fin 4))
      = ∑ _e ∈ (starGraph (0 : Fin 4)).edgeFinset, (1 / Real.sqrt 3 : ℝ) := by
    unfold randic
    apply Finset.sum_congr
    · ext x
      simp only [mem_edgeFinset]
    · exact hterm
  rw [hsum, edgeFinset_star04]
  simp
  have hs : (0:ℝ) < Real.sqrt 3 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem edgeSet_star04_cases (e : (starGraph (0 : Fin 4)).edgeSet) :
    (e : Sym2 (Fin 4)) = s(0,1) ∨ (e : Sym2 (Fin 4)) = s(0,2) ∨ (e : Sym2 (Fin 4)) = s(0,3) := by
  have he : (e : Sym2 (Fin 4)) ∈ (starGraph (0 : Fin 4)).edgeSet := e.2
  obtain ⟨u, v, huv⟩ : ∃ u v, (e : Sym2 (Fin 4)) = s(u,v) := by
    induction (e : Sym2 (Fin 4)) using Sym2.inductionOn with
    | _ a b => exact ⟨a, b, rfl⟩
  rw [huv] at he ⊢
  rw [mem_edgeSet, starGraph_adj] at he
  fin_cases u <;> fin_cases v <;> simp_all


noncomputable instance : Fintype (starGraph (0 : Fin 4)).edgeSet :=
  Fintype.ofFinite _

noncomputable instance : Fintype (starGraph (0 : Fin 4)).lineGraph.edgeSet :=
  Fintype.ofFinite _

-- The three vertices of the line graph
abbrev e01 : (starGraph (0 : Fin 4)).edgeSet := ⟨s(0,1), by simp [mem_edgeSet, starGraph_adj]⟩
abbrev e02 : (starGraph (0 : Fin 4)).edgeSet := ⟨s(0,2), by simp [mem_edgeSet, starGraph_adj]⟩
abbrev e03 : (starGraph (0 : Fin 4)).edgeSet := ⟨s(0,3), by simp [mem_edgeSet, starGraph_adj]⟩

theorem cases_line (e : (starGraph (0 : Fin 4)).edgeSet) :
    e = e01 ∨ e = e02 ∨ e = e03 := by
  rcases edgeSet_star04_cases e with h | h | h
  · left; exact Subtype.ext h
  · right; left; exact Subtype.ext h
  · right; right; exact Subtype.ext h

theorem dg_line_star (e : (starGraph (0 : Fin 4)).edgeSet) :
    dg (starGraph (0 : Fin 4)).lineGraph e = 2 := by
  unfold dg
  rcases cases_line e with rfl | rfl | rfl
  · have hset : (starGraph (0 : Fin 4)).lineGraph.neighborSet e01 = {e02, e03} := by
      ext f
      rw [mem_neighborSet, lineGraph_adj_iff_exists]
      constructor
      · rintro ⟨hne, v, hv1, hv2⟩
        rcases cases_line f with rfl | rfl | rfl
        · exact absurd rfl hne
        · left; rfl
        · right; rfl
      · intro hf
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
        rcases hf with rfl | rfl
        · refine ⟨?_, 0, ?_, ?_⟩
          · intro hcon; have := congrArg Subtype.val hcon; simp [e01, e02] at this
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
        · refine ⟨?_, 0, ?_, ?_⟩
          · intro hcon; have := congrArg Subtype.val hcon; simp [e01, e03] at this
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
    rw [hset, Nat.card_eq_fintype_card]
    simp
  · have hset : (starGraph (0 : Fin 4)).lineGraph.neighborSet e02 = {e01, e03} := by
      ext f
      rw [mem_neighborSet, lineGraph_adj_iff_exists]
      constructor
      · rintro ⟨hne, v, hv1, hv2⟩
        rcases cases_line f with rfl | rfl | rfl
        · left; rfl
        · exact absurd rfl hne
        · right; rfl
      · intro hf
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
        rcases hf with rfl | rfl
        · refine ⟨?_, 0, ?_, ?_⟩
          · intro hcon; have := congrArg Subtype.val hcon; simp [e02, e01] at this
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
        · refine ⟨?_, 0, ?_, ?_⟩
          · intro hcon; have := congrArg Subtype.val hcon; simp [e02, e03] at this
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
    rw [hset, Nat.card_eq_fintype_card]
    simp
  · have hset : (starGraph (0 : Fin 4)).lineGraph.neighborSet e03 = {e01, e02} := by
      ext f
      rw [mem_neighborSet, lineGraph_adj_iff_exists]
      constructor
      · rintro ⟨hne, v, hv1, hv2⟩
        rcases cases_line f with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd rfl hne
      · intro hf
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
        rcases hf with rfl | rfl
        · refine ⟨?_, 0, ?_, ?_⟩
          · intro hcon; have := congrArg Subtype.val hcon; simp [e03, e01] at this
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
        · refine ⟨?_, 0, ?_, ?_⟩
          · intro hcon; have := congrArg Subtype.val hcon; simp [e03, e02] at this
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
          · exact Sym2.mem_iff.mpr (Or.inl rfl)
    rw [hset, Nat.card_eq_fintype_card]
    simp

theorem edgeFinset_line_star :
    (starGraph (0 : Fin 4)).lineGraph.edgeFinset = {s(e01, e02), s(e01, e03), s(e02, e03)} := by
  classical
  ext e
  simp only [mem_edgeFinset, mem_insert, mem_singleton]
  constructor
  · intro he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet, lineGraph_adj_iff_exists] at he
      rcases cases_line x with rfl | rfl | rfl <;> rcases cases_line y with rfl | rfl | rfl
      · exact absurd rfl he.1
      · left; rfl
      · right; left; rfl
      · left; exact Sym2.eq_swap
      · exact absurd rfl he.1
      · right; right; rfl
      · right; left; exact Sym2.eq_swap
      · right; right; exact Sym2.eq_swap
      · exact absurd rfl he.1
  · intro he
    rcases he with rfl | rfl | rfl
    · rw [mem_edgeSet, lineGraph_adj_iff_exists]
      refine ⟨?_, 0, ?_, ?_⟩
      · intro hcon; have := congrArg Subtype.val hcon; simp [e01, e02] at this
      · exact Sym2.mem_iff.mpr (Or.inl rfl)
      · exact Sym2.mem_iff.mpr (Or.inl rfl)
    · rw [mem_edgeSet, lineGraph_adj_iff_exists]
      refine ⟨?_, 0, ?_, ?_⟩
      · intro hcon; have := congrArg Subtype.val hcon; simp [e01, e03] at this
      · exact Sym2.mem_iff.mpr (Or.inl rfl)
      · exact Sym2.mem_iff.mpr (Or.inl rfl)
    · rw [mem_edgeSet, lineGraph_adj_iff_exists]
      refine ⟨?_, 0, ?_, ?_⟩
      · intro hcon; have := congrArg Subtype.val hcon; simp [e02, e03] at this
      · exact Sym2.mem_iff.mpr (Or.inl rfl)
      · exact Sym2.mem_iff.mpr (Or.inl rfl)

theorem randic_line_star : randic (starGraph (0 : Fin 4)).lineGraph = 3 / 2 := by
  classical
  have hterm : ∀ e ∈ (starGraph (0 : Fin 4)).lineGraph.edgeFinset,
      Sym2.lift ⟨fun u v => 1 / Real.sqrt (dg (starGraph (0:Fin 4)).lineGraph u * dg (starGraph (0:Fin 4)).lineGraph v),
        fun u v => by simp only [mul_comm]⟩ e = 1 / 2 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      show 1 / Real.sqrt (dg (starGraph (0:Fin 4)).lineGraph x * dg (starGraph (0:Fin 4)).lineGraph y) = 1 / 2
      rw [dg_line_star x, dg_line_star y]
      norm_num
  have hsum : randic (starGraph (0 : Fin 4)).lineGraph
      = ∑ _e ∈ (starGraph (0 : Fin 4)).lineGraph.edgeFinset, (1 / 2 : ℝ) := by
    unfold randic
    apply Finset.sum_congr
    · ext x
      simp only [mem_edgeFinset]
    · exact hterm
  rw [hsum, edgeFinset_line_star]
  rw [Finset.sum_insert (by decide : s(e01,e02) ∉ ({s(e01,e03), s(e02,e03)} : Finset (Sym2 (starGraph (0:Fin 4)).edgeSet))),
    Finset.sum_insert (by decide : s(e01,e03) ∉ ({s(e02,e03)} : Finset (Sym2 (starGraph (0:Fin 4)).edgeSet))),
    Finset.sum_singleton]
  norm_num

theorem star_remark_proof :
    randic (SimpleGraph.starGraph (0 : Fin 4)) = Real.sqrt 3 ∧
      randic (SimpleGraph.starGraph (0 : Fin 4)).lineGraph = 3 / 2 ∧ (3 / 2 : ℝ) < Real.sqrt 3 := by
  refine ⟨randic_star, randic_line_star, ?_⟩
  rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 3 / 2)]
  norm_num

end Ilic2026

theorem solution :
    Ilic2026.randic (SimpleGraph.starGraph (0 : Fin 4)) = Real.sqrt 3 ∧
      Ilic2026.randic (SimpleGraph.starGraph (0 : Fin 4)).lineGraph = 3 / 2 ∧ (3 / 2 : ℝ) < Real.sqrt 3 :=
  Ilic2026.star_remark_proof

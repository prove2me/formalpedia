-- Prove2me | solution 1 for KIIDEdgeMatch.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:22:20.484042+00:00
-- url     : https://prove2.me/submissions/83748fd2-eaea-422d-8c07-10240e4d7613

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch
open Classical
namespace LemB1

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem verts_insert (e : E) (S : Finset E) (v : V) :
    v ∈ G.verts (insert e S) ↔ v ∈ G.verts S ∨ v ∈ G.ends e := by
  simp only [TypeGraph.verts, Set.mem_ofPred_eq, Finset.mem_insert]
  constructor
  · rintro ⟨f, rfl | hf, hv⟩
    · exact Or.inr hv
    · exact Or.inl ⟨f, hf, hv⟩
  · rintro (⟨f, hf, hv⟩ | hv)
    · exact ⟨f, Or.inr hf, hv⟩
    · exact ⟨e, Or.inl rfl, hv⟩

theorem exists_mem_ends (e : E) : ∃ v, v ∈ G.ends e := by
  induction G.ends e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

theorem not_mem_of_free {X : Set V} {S : Finset E} {e : E} (h : G.FreeFor X S e) : e ∉ S := by
  intro he
  obtain ⟨v, hv⟩ := exists_mem_ends G e
  exact (h v hv).2 ⟨e, he, hv⟩

/-- the number of edges of `b` touching `X` -/
noncomputable def tX (X : Set V) (b : Finset E) : ℕ := (b.filter fun e => ∃ v ∈ G.ends e, v ∈ X).card

/-- vertices outside `X` matched in `a` but not in `b` -/
noncomputable def Fab (X : Set V) (a b : Finset E) : ℕ :=
  (Finset.univ.filter fun v => v ∉ X ∧ v ∈ G.verts a ∧ v ∉ G.verts b).card

def Inv (X : Set V) (a b : Finset E) : Prop := b.card + Fab G X a b ≤ a.card + tX G X b

theorem Fab_mono_b (X : Set V) (a b : Finset E) (e : E) : Fab G X a (insert e b) ≤ Fab G X a b := by
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  refine ⟨hv.1, hv.2.1, fun h => hv.2.2 ((verts_insert G e b v).mpr (Or.inl h))⟩

theorem step (X : Set V) (a b : Finset E) (e : E) (hI : Inv G X a b) :
    Inv G X (if G.FreeFor X a e then insert e a else a)
      (if G.FreeFor ∅ b e then insert e b else b) := by
  unfold Inv at *
  by_cases hA : G.FreeFor X a e <;> by_cases hB : G.FreeFor ∅ b e
  · -- both accept
    rw [if_pos hA, if_pos hB]
    have hea := not_mem_of_free G hA
    have heb := not_mem_of_free G hB
    have ht : tX G X (insert e b) = tX G X b := by
      unfold tX
      rw [Finset.filter_insert, if_neg]
      rintro ⟨v, hv, hvX⟩
      exact (hA v hv).1 hvX
    have hF : Fab G X (insert e a) (insert e b) ≤ Fab G X a b := by
      apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, verts_insert] at hv ⊢
      obtain ⟨h1, h2 | h2, h3⟩ := hv
      · exact ⟨h1, h2, fun h => h3 (Or.inl h)⟩
      · exact absurd (Or.inr h2) h3
    rw [Finset.card_insert_of_notMem hea, Finset.card_insert_of_notMem heb, ht]
    omega
  · -- only the blocked run accepts
    rw [if_pos hA, if_neg hB]
    have hea := not_mem_of_free G hA
    simp only [TypeGraph.FreeFor, Set.mem_empty_iff_false, not_false_eq_true, true_and,
      not_forall, not_not] at hB
    obtain ⟨u, hu, hub⟩ := hB
    have hF : Fab G X (insert e a) b ≤ Fab G X a b + 1 := by
      have hsub : (Finset.univ.filter fun v => v ∉ X ∧ v ∈ G.verts (insert e a) ∧ v ∉ G.verts b) ⊆
          insert (Sym2.Mem.other hu) (Finset.univ.filter fun v => v ∉ X ∧ v ∈ G.verts a ∧ v ∉ G.verts b) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, verts_insert] at hv
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨h1, h2 | h2, h3⟩ := hv
        · exact Or.inr ⟨h1, h2, h3⟩
        · left
          have hz := Sym2.other_spec hu
          rw [← hz, Sym2.mem_iff] at h2
          rcases h2 with rfl | rfl
          · exact absurd hub h3
          · rfl
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_insert_of_notMem hea]
    omega
  · -- only the free run accepts
    rw [if_neg hA, if_pos hB]
    have heb := not_mem_of_free G hB
    by_cases hX : ∃ v ∈ G.ends e, v ∈ X
    · have ht : tX G X (insert e b) = tX G X b + 1 := by
        unfold tX
        rw [Finset.filter_insert, if_pos hX, Finset.card_insert_of_notMem]
        exact fun h => heb (Finset.mem_filter.mp h).1
      have hF := Fab_mono_b G X a b e
      rw [Finset.card_insert_of_notMem heb, ht]
      omega
    · have ht : tX G X (insert e b) = tX G X b := by
        unfold tX
        rw [Finset.filter_insert, if_neg hX]
      push Not at hX
      -- some endpoint is matched in `a`
      simp only [TypeGraph.FreeFor, not_forall] at hA
      obtain ⟨u, hu, hua⟩ := hA
      have huX : u ∉ X := hX u hu
      have hua' : u ∈ G.verts a := by tauto
      have hub : u ∉ G.verts b := (hB u hu).2
      have hF : Fab G X a (insert e b) + 1 ≤ Fab G X a b := by
        have hsub : (Finset.univ.filter fun v => v ∉ X ∧ v ∈ G.verts a ∧ v ∉ G.verts (insert e b)) ⊆
            (Finset.univ.filter fun v => v ∉ X ∧ v ∈ G.verts a ∧ v ∉ G.verts b).erase u := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, verts_insert] at hv
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hv.1, hv.2.1, fun h => hv.2.2 (Or.inl h)⟩
          rintro rfl; exact hv.2.2 (Or.inr hu)
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (by simp [huX, hua', hub])] at this
        have hpos : 0 < Fab G X a b := Finset.card_pos.mpr ⟨u, by simp [huX, hua', hub]⟩
        unfold Fab at hpos ⊢; omega
      rw [Finset.card_insert_of_notMem heb, ht]
      omega
  · rw [if_neg hA, if_neg hB]; exact hI

theorem run_inv (X : Set V) : ∀ (K : List E) (k : ℕ) (a b : Finset E), Inv G X a b →
    Inv G X (G.runFrom (fun _ _ => True) X k K a) (G.runFrom (fun _ _ => True) ∅ k K b) := by
  intro K
  induction K with
  | nil => intro k a b h; exact h
  | cons e K ih =>
    intro k a b h
    simp only [TypeGraph.runFrom, true_and]
    exact ih _ _ _ (step G X a b e h)

end LemB1
end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (K : List E)
    (X : Set V) : (G.auxMatching K ∅ X).card ≤ (G.auxMatching K X ∅).card := by
  have h0 : LemB1.Inv G X ∅ ∅ := by
    unfold LemB1.Inv LemB1.Fab LemB1.tX
    simp [TypeGraph.verts]
  have hI := LemB1.run_inv G X K 1 ∅ ∅ h0
  unfold LemB1.Inv at hI
  set a := G.runFrom (fun _ _ => True) X 1 K ∅
  set b := G.runFrom (fun _ _ => True) ∅ 1 K ∅
  have ha : G.auxMatching K X ∅ = a := by
    unfold TypeGraph.auxMatching TypeGraph.greedySet
    simp [a]
  have hb : (G.auxMatching K ∅ X).card + LemB1.tX G X b = b.card := by
    unfold TypeGraph.auxMatching TypeGraph.greedySet LemB1.tX
    have hf : b.filter (fun e => ∀ v ∈ G.ends e, v ∉ X) =
        b.filter (fun e => ¬ ∃ v ∈ G.ends e, v ∈ X) := by
      apply Finset.filter_congr; intro e _; simp
    rw [show G.runFrom (fun _ _ => True) ∅ 1 K ∅ = b from rfl, hf, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  rw [ha]
  omega

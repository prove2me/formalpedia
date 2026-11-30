-- Prove2me | solution 1 for AgnosticTNS.Aux.R620.width_does_not_bound_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:37:31.198027+00:00
-- url     : https://prove2.me/submissions/716bf594-e744-456b-a4cb-50ecce54bb20

import Mathlib
import Definitions.hex_8f.hex_ab.Def_AgnosticTNS_Supplement_tcWidth
open Classical

namespace AgnosticTNS.Aux.R620pf
open AgnosticTNS AgnosticTNS.Supplement

lemma suppress_all {α : Type*} [DecidableEq α] (core : α → Prop) :
    ∀ (P K : Finset α), (∀ k ∈ K, core k) → (∀ p ∈ P, ¬ core p) →
      Relation.ReflTransGen (SuppressStep core) (K ∪ P, fun _ _ => 0) (K, fun _ _ => 0) := by
  intro P
  induction P using Finset.induction_on with
  | empty => intro K _ _; rw [Finset.union_empty]
  | insert z P hz ih =>
    intro K hK hP
    have hzc : ¬ core z := hP z (Finset.mem_insert_self _ _)
    have hzK : z ∉ K := fun h => hzc (hK z h)
    have hstep : SuppressStep core (K ∪ insert z P, fun _ _ => 0) (K ∪ P, fun _ _ => 0) := by
      refine ⟨z, by simp, hzc, Or.inl ⟨by simp, ?_⟩⟩
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (h | h)
        · exact ⟨fun e => hzK (e ▸ h), Or.inl h⟩
        · exact ⟨fun e => hz (e ▸ h), Or.inr (Or.inr h)⟩
      · rintro ⟨hne, h | h | h⟩
        · exact Or.inl h
        · exact absurd h hne
        · exact Or.inr h
    exact Relation.ReflTransGen.head hstep (ih K hK fun p hp => hP p (Finset.mem_insert_of_mem hp))

noncomputable def starDecomp (n : ℕ) (hn : 0 < n) : TreeCutDecomp n where
  N := n
  T := SimpleGraph.starGraph ⟨0, hn⟩
  root := ⟨0, hn⟩
  X := fun t => {t}
  isTree := SimpleGraph.isTree_starGraph _
  bags_disjoint := fun s t h => by simpa using h
  bags_cover := fun v => ⟨v, by simp⟩

lemma torsoMult_bot (n : ℕ) (D : TreeCutDecomp n) (t : Fin D.N) :
    torsoMult (⊥ : SimpleGraph (Fin n)) D t = fun _ _ => 0 := by
  funext a b
  unfold torsoMult
  rcases a with u | s <;> rcases b with v | s' <;> simp

lemma tor_le_one (n : ℕ) (hn : 0 < n) (t : Fin (starDecomp n hn).N) :
    tor (⊥ : SimpleGraph (Fin n)) (starDecomp n hn) t ≤ 1 := by
  set A := ((starDecomp n hn).X t).disjSum (Finset.univ.filter fun u => (starDecomp n hn).T.Adj t u)
  set K := A.filter fun a => a.isLeft = true
  set P := A.filter fun a => ¬ a.isLeft = true
  have hKP : K ∪ P = A := Finset.filter_union_filter_not_eq _ _
  have hrel := suppress_all (fun a : Fin n ⊕ Fin (starDecomp n hn).N => a.isLeft = true) P K
    (fun k hk => (Finset.mem_filter.1 hk).2) (fun p hp => (Finset.mem_filter.1 hp).2)
  rw [hKP] at hrel
  have hK1 : K.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [K, A, Finset.mem_filter, Finset.mem_disjSum] at ha hb
    obtain ⟨⟨x, hx, rfl⟩ | ⟨y, -, rfl⟩, ha2⟩ := ha <;> obtain ⟨⟨x', hx', rfl⟩ | ⟨y', -, rfl⟩, hb2⟩ := hb
    · have e1 : x = t := Finset.mem_singleton.1 hx
      have e2 : x' = t := Finset.mem_singleton.1 hx'
      rw [e1, e2]
    all_goals simp at ha2 hb2
  have hirr : ¬ ∃ B', SuppressStep (fun a : Fin n ⊕ Fin (starDecomp n hn).N => a.isLeft = true)
      (K, fun _ _ => 0) B' := by
    rintro ⟨B', z, hz, hzc, -⟩
    exact hzc (Finset.mem_filter.1 hz).2
  unfold tor
  have hmem : K.card ∈ {c | ∃ B : Finset (Fin n ⊕ Fin (starDecomp n hn).N) ×
      (Fin n ⊕ Fin (starDecomp n hn).N → Fin n ⊕ Fin (starDecomp n hn).N → ℕ),
      Relation.ReflTransGen (SuppressStep fun a => a.isLeft = true)
        (((starDecomp n hn).X t).disjSum (Finset.univ.filter fun u => (starDecomp n hn).T.Adj t u),
          torsoMult ⊥ (starDecomp n hn) t) B ∧
      (¬ ∃ B', SuppressStep (fun a => a.isLeft = true) B B') ∧ B.1.card = c} := by
    refine ⟨(K, fun _ _ => 0), ?_, hirr, rfl⟩
    rw [torsoMult_bot]; exact hrel
  exact (Nat.sInf_le hmem).trans hK1

lemma adh_zero (n : ℕ) (D : TreeCutDecomp n) (t : Fin D.N) :
    adh (⊥ : SimpleGraph (Fin n)) D t = 0 := by
  unfold adh
  split_ifs
  · rfl
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro e
    exact absurd e.2 (by simp)

lemma maxDeg_inst {V : Type} [Fintype V] (G : SimpleGraph V) (i1 i2 : DecidableRel G.Adj) :
    @SimpleGraph.maxDegree V G _ i1 = @SimpleGraph.maxDegree V G _ i2 := by
  congr

end AgnosticTNS.Aux.R620pf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.R620pf in
theorem solution (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n),
      (∀ t, (D.X t).Nonempty) ∧ tcWidth G D ≤ 1 ∧ N ≤ D.T.maxDegree := by
  refine ⟨N + 1, ⊥, starDecomp (N + 1) (by omega), fun t => ⟨t, Finset.mem_singleton_self t⟩, ?_, ?_⟩
  · unfold tcWidth
    apply Finset.sup_le
    intro t _
    rw [adh_zero]
    exact max_le (by omega) (tor_le_one _ _ t)
  · have h := (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin (N + 1))).degree_le_maxDegree ⟨0, by omega⟩
    rw [SimpleGraph.degree_starGraph_center] at h
    rw [Fintype.card_fin, Nat.add_sub_cancel] at h
    convert h using 1
    exact maxDeg_inst _ _ _

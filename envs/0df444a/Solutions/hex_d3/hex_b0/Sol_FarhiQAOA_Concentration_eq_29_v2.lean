-- Prove2me | solution 1 for FarhiQAOA.Concentration.eq_29_v2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:47:24.419202+00:00
-- url     : https://prove2.me/submissions/edcf680a-4f00-4a8a-bffd-c304319c21ce

import Mathlib
import Definitions.hex_a6.hex_8d.Def_FarhiQAOA_Concentration_Setting

open FarhiQAOA.Concentration

namespace FarhiQAOAEq29v2

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (j k : Fin n)

/-- `ball m`: vertices reachable from `{j, k}` in at most `m` steps. -/
def ball : ℕ → Finset (Fin n)
  | 0 => {j, k}
  | m + 1 => ball m ∪ Finset.univ.filter fun u => ∃ w ∈ ball m, G.Adj w u

lemma ball_mono_succ (m : ℕ) : ball G j k m ⊆ ball G j k (m + 1) := by
  intro x hx; simp only [ball, Finset.mem_union]; exact Or.inl hx

lemma ball_mono {m m' : ℕ} (h : m ≤ m') : ball G j k m ⊆ ball G j k m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ball_mono_succ G j k _)

lemma adj_mem_ball {m : ℕ} {w u : Fin n} (hw : w ∈ ball G j k m) (h : G.Adj w u) :
    u ∈ ball G j k (m + 1) := by
  simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨w, hw, h⟩

lemma walk_mem_ball {t : Fin n} (ht : t ∈ ball G j k 0) :
    ∀ {u : Fin n} (w : G.Walk u t), u ∈ ball G j k w.length
  | _, .nil => ht
  | _, .cons h w => by
      rw [SimpleGraph.Walk.length_cons]
      exact adj_mem_ball G j k (walk_mem_ball ht w) h.symm

lemma mem_ball_of_edist {t u : Fin n} (ht : t ∈ ball G j k 0) {p : ℕ}
    (h : G.edist u t ≤ (p : ℕ∞)) : u ∈ ball G j k p := by
  have hne : G.edist u t ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  rw [← hw] at h
  exact ball_mono G j k (by exact_mod_cast h) (walk_mem_ball G j k ht w)

lemma filter_card_le_one (hdeg : ∀ u, G.degree u ≤ 2) {u w : Fin n} {S : Finset (Fin n)}
    (hwu : G.Adj u w) (hw : w ∈ S) : ((G.neighborFinset u).filter (· ∉ S)).card ≤ 1 := by
  have hwN : w ∈ G.neighborFinset u := by simpa using hwu
  have hs : (G.neighborFinset u).filter (· ∉ S) ⊆ (G.neighborFinset u).erase w := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_erase.2 ⟨?_, hx.1⟩
    rintro rfl; exact hx.2 hw
  have := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hwN, SimpleGraph.card_neighborFinset_eq_degree] at this
  have := hdeg u
  omega

lemma invariant (hdeg : ∀ u, G.degree u ≤ 2) (hjk : G.Adj j k) (m : ℕ) :
    (ball G j k m).card ≤ 2 * m + 2 ∧
    ∃ F ⊆ ball G j k m, F.card ≤ 2 ∧
      (∀ u ∈ ball G j k m, u ∉ F → ∀ v, G.Adj u v → v ∈ ball G j k m) ∧
      (∀ u ∈ F, ((G.neighborFinset u).filter (· ∉ ball G j k m)).card ≤ 1) := by
  induction m with
  | zero =>
    have hj : ∀ u ∈ ({j, k} : Finset (Fin n)),
        ((G.neighborFinset u).filter (· ∉ ball G j k 0)).card ≤ 1 := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact filter_card_le_one G hdeg hjk (by simp [ball])
      · rw [Finset.mem_singleton.1 hu]
        exact filter_card_le_one G hdeg hjk.symm (by simp [ball])
    refine ⟨?_, {j, k}, le_rfl, Finset.card_le_two, ?_, hj⟩
    · simpa [ball] using Finset.card_le_two (a := j) (b := k)
    · intro u hu hF; exact absurd hu (by simpa [ball] using hF)
  | succ m ih =>
    obtain ⟨hc, F, hFs, hFc, hint, hfr⟩ := ih
    set B := ball G j k m
    set F' := ball G j k (m + 1) \ B
    have hsub : F' ⊆ F.biUnion fun u => (G.neighborFinset u).filter (· ∉ B) := by
      intro u hu
      rw [Finset.mem_sdiff] at hu
      obtain ⟨hu1, hu2⟩ := hu
      simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
      rcases hu1 with h | ⟨w, hw, hwu⟩
      · exact absurd h hu2
      by_cases hwF : w ∈ F
      · exact Finset.mem_biUnion.2 ⟨w, hwF, by simp [hwu, hu2]⟩
      · exact absurd (hint w hw hwF u hwu) hu2
    have hF'c : F'.card ≤ 2 := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      calc ∑ u ∈ F, ((G.neighborFinset u).filter (· ∉ B)).card ≤ ∑ _u ∈ F, 1 :=
            Finset.sum_le_sum hfr
        _ = F.card := by simp
        _ ≤ 2 := hFc
    refine ⟨?_, F', Finset.sdiff_subset, hF'c, ?_, ?_⟩
    · have : ball G j k (m + 1) ⊆ B ∪ F' := by
        intro x hx; by_cases h : x ∈ B
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h⟩)
      have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      omega
    · intro u hu hF v huv
      have huB : u ∈ B := by
        by_contra h; exact hF (Finset.mem_sdiff.2 ⟨hu, h⟩)
      exact adj_mem_ball G j k huB huv
    · intro u hu
      rw [Finset.mem_sdiff] at hu
      obtain ⟨hu1, hu2⟩ := hu
      simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
      rcases hu1 with h | ⟨w, hw, hwu⟩
      · exact absurd h hu2
      exact filter_card_le_one G hdeg hwu.symm (ball_mono_succ G j k m hw)


lemma layer_card (hdeg : ∀ u, G.degree u ≤ 2) (hjk : G.Adj j k) (m : ℕ) :
    (ball G j k (m + 1) \ ball G j k m).card ≤ 2 := by
  obtain ⟨-, F, -, hFc, hint, hfr⟩ := invariant G j k hdeg hjk m
  set B := ball G j k m
  have hsub : ball G j k (m + 1) \ B ⊆
      F.biUnion fun u => (G.neighborFinset u).filter (· ∉ B) := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    obtain ⟨hu1, hu2⟩ := hu
    simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
    rcases hu1 with h | ⟨w, hw, hwu⟩
    · exact absurd h hu2
    by_cases hwF : w ∈ F
    · exact Finset.mem_biUnion.2 ⟨w, hwF, by simp [hwu, hu2]⟩
    · exact absurd (hint w hw hwF u hwu) hu2
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ u ∈ F, ((G.neighborFinset u).filter (· ∉ B)).card ≤ ∑ _u ∈ F, 1 :=
        Finset.sum_le_sum hfr
    _ = F.card := by simp
    _ ≤ 2 := hFc

/-- Edges at `u` whose other endpoint lies outside `S`. -/
def outEdges (u : Fin n) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (edgePairs G).filter fun e => (e.1 = u ∧ e.2 ∉ S) ∨ (e.2 = u ∧ e.1 ∉ S)

lemma outEdges_card (hdeg : ∀ u, G.degree u ≤ 2) {u w : Fin n} {S : Finset (Fin n)}
    (hwu : G.Adj u w) (hw : w ∈ S) : (outEdges G u S).card ≤ 1 := by
  have h1 := filter_card_le_one G hdeg hwu hw
  rw [Finset.card_le_one] at h1 ⊢
  intro a ha b hb
  simp only [outEdges, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have mem : ∀ x, G.Adj u x → x ∉ S → x ∈ (G.neighborFinset u).filter (· ∉ S) := by
    intro x hx hxS; simp [hx, hxS]
  obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
  rcases ha3 with ⟨hau, haS⟩ | ⟨hau, haS⟩ <;> rcases hb3 with ⟨hbu, hbS⟩ | ⟨hbu, hbS⟩
  · have := h1 _ (mem a.2 (hau ▸ ha2) haS) _ (mem b.2 (hbu ▸ hb2) hbS)
    exact Prod.ext (hau.trans hbu.symm) this
  · have := h1 _ (mem a.2 (hau ▸ ha2) haS) _ (mem b.1 (hbu ▸ hb2.symm) hbS)
    omega
  · have := h1 _ (mem a.1 (hau ▸ ha2.symm) haS) _ (mem b.2 (hbu ▸ hb2) hbS)
    omega
  · have := h1 _ (mem a.1 (hau ▸ ha2.symm) haS) _ (mem b.1 (hbu ▸ hb2.symm) hbS)
    exact Prod.ext this (hau.trans hbu.symm)

/-- Edges with an endpoint in `ball m`. -/
def nearEdges (m : ℕ) : Finset (Fin n × Fin n) :=
  (edgePairs G).filter fun e => e.1 ∈ ball G j k m ∨ e.2 ∈ ball G j k m

lemma nearEdges_card (hdeg : ∀ u, G.degree u ≤ 2) (hjk : G.Adj j k) (m : ℕ) :
    (nearEdges G j k m).card ≤ 2 * m + 3 := by
  induction m with
  | zero =>
    have hsub : nearEdges G j k 0 ⊆ {(min j k, max j k)} ∪
        (outEdges G j (ball G j k 0) ∪ outEdges G k (ball G j k 0)) := by
      intro e he
      simp only [nearEdges, outEdges, edgePairs, ball, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at he ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      have hne : j ≠ k := hjk.ne
      by_cases hin : (e.1 = j ∨ e.1 = k) ∧ (e.2 = j ∨ e.2 = k)
      · left
        obtain ⟨a, b⟩ := e
        simp only at h1 h2 hin ⊢
        rcases hin with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd h1 (lt_irrefl _)
        · simp [min_eq_left h1.le, max_eq_right h1.le]
        · simp [min_eq_right h1.le, max_eq_left h1.le]
        · exact absurd h1 (lt_irrefl _)
      · right
        tauto
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have hj := outEdges_card G hdeg hjk (S := ball G j k 0) (by simp [ball])
    have hk := outEdges_card G hdeg hjk.symm (S := ball G j k 0) (by simp [ball])
    have := (Finset.card_union_le (outEdges G j (ball G j k 0)) (outEdges G k (ball G j k 0)))
    simp only [Finset.card_singleton]
    omega
  | succ m ih =>
    set B := ball G j k m
    set L := ball G j k (m + 1) \ B
    have hsub : nearEdges G j k (m + 1) ⊆
        nearEdges G j k m ∪ L.biUnion fun u => outEdges G u B := by
      intro e he
      by_cases h : e ∈ nearEdges G j k m
      · exact Finset.mem_union_left _ h
      apply Finset.mem_union_right
      simp only [nearEdges, Finset.mem_filter, not_and, not_or] at he h
      obtain ⟨he1, he2⟩ := he
      obtain ⟨h1, h2⟩ := h he1
      rcases he2 with h3 | h3
      · refine Finset.mem_biUnion.2 ⟨e.1, Finset.mem_sdiff.2 ⟨h3, h1⟩, ?_⟩
        simp only [outEdges, Finset.mem_filter]
        exact ⟨he1, Or.inl ⟨trivial, h2⟩⟩
      · refine Finset.mem_biUnion.2 ⟨e.2, Finset.mem_sdiff.2 ⟨h3, h2⟩, ?_⟩
        simp only [outEdges, Finset.mem_filter]
        exact ⟨he1, Or.inr ⟨trivial, h1⟩⟩
    have hL : ∀ u ∈ L, (outEdges G u B).card ≤ 1 := by
      intro u hu
      rw [Finset.mem_sdiff] at hu
      obtain ⟨hu1, hu2⟩ := hu
      simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
      rcases hu1 with h | ⟨w, hw, hwu⟩
      · exact absurd h hu2
      exact outEdges_card G hdeg hwu.symm hw
    have hLc := layer_card G j k hdeg hjk m
    have hb : (L.biUnion fun u => outEdges G u B).card ≤ 2 := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ u ∈ L, (outEdges G u B).card ≤ ∑ _u ∈ L, 1 := Finset.sum_le_sum hL
        _ = L.card := by simp
        _ ≤ 2 := hLc
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega

end FarhiQAOAEq29v2

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 2) (p : ℕ) (j k : Fin n) (hjk : G.Adj j k) :
    ((edgePairs G).filter fun e =>
        ¬ Disjoint (lightCone G p j k) (lightCone G p e.1 e.2)).card ≤ 4 * p + 4 := by
  refine le_trans (Finset.card_le_card ?_)
    ((FarhiQAOAEq29v2.nearEdges_card G j k hdeg hjk (2 * p)).trans (by omega))
  intro e he
  simp only [Finset.mem_filter, Finset.not_disjoint_iff] at he
  obtain ⟨he, u, hu, hu'⟩ := he
  simp only [lightCone, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
  have h0 : ∀ t ∈ ({j, k} : Finset (Fin n)), t ∈ FarhiQAOAEq29v2.ball G j k 0 := by
    intro t ht; simpa [FarhiQAOAEq29v2.ball] using ht
  have key : ∀ x t, t ∈ ({j, k} : Finset (Fin n)) → G.edist u x ≤ (p : ℕ∞) →
      G.edist u t ≤ (p : ℕ∞) → x ∈ FarhiQAOAEq29v2.ball G j k (2 * p) := by
    intro x t ht hx htu
    refine FarhiQAOAEq29v2.mem_ball_of_edist G j k (h0 t ht) ?_
    calc G.edist x t ≤ G.edist x u + G.edist u t := SimpleGraph.edist_triangle
      _ ≤ (p : ℕ∞) + p := by rw [SimpleGraph.edist_comm]; exact add_le_add hx htu
      _ = ((2 * p : ℕ) : ℕ∞) := by push_cast; ring
  simp only [FarhiQAOAEq29v2.nearEdges, Finset.mem_filter]
  refine ⟨he, ?_⟩
  rcases hu with h | h <;> rcases hu' with h' | h'
  · exact Or.inl (key _ j (by simp) h' h)
  · exact Or.inr (key _ j (by simp) h' h)
  · exact Or.inl (key _ k (by simp) h' h)
  · exact Or.inr (key _ k (by simp) h' h)

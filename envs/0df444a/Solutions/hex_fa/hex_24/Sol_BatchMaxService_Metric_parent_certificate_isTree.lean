-- Prove2me | solution 1 for BatchMaxService.Metric.parent_certificate_isTree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:11:16.539135+00:00
-- url     : https://prove2.me/submissions/5a628b0a-8719-46cf-8bb8-38471584e058

import Definitions.hex_7f.hex_15.Def_BatchMaxService_Metric_Trees
open BatchMaxService.Metric CombOpt.SpanningTree
namespace GParentAux
def wapp {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (wapp p q)
theorem wapp_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (wapp p q).edges = p.edges ++ q.edges := by
  induction p with
  | nil _ => rfl
  | cons e h p ih => simp [wapp, Graph.Walk.edges, ih]
def wrev {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v : V} → G.Walk u v → G.Walk v u
  | _, _, .nil v => .nil v
  | u, _, .cons (v := v) e h p => wapp (wrev p) (.cons e (by rw [h]; exact Sym2.eq_swap) (.nil u))
theorem wrev_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} {u v : V} (p : G.Walk u v) :
    (wrev p).edges = p.edges.reverse := by
  induction p with
  | nil _ => rfl
  | cons e h p ih => simp [wrev, wapp_edges, ih, Graph.Walk.edges]
end GParentAux
open GParentAux
theorem G_down {n : ℕ} (V : Finset (Fin n)) (E : Finset (Sym2 (Fin n)))
    (root : Fin n) (rank : Fin n → ℕ) (par : Fin n → Fin n)
    (hpar : ∀ y ∈ V, y ≠ root → par y ∈ V ∧ rank (par y) < rank y ∧ s(par y, y) ∈ E)
    (hE : ∀ e ∈ E, ∃ y ∈ V, y ≠ root ∧ e = s(par y, y)) :
    ∀ {x b : {x // x ∈ V}} (p : (completeGraph V).Walk x b),
      (∀ e ∈ p.edges, e ∈ localEdges V E) → p.edges.Nodup →
      (∀ e ∈ p.edges, Sym2.map Subtype.val e ≠ s(par x.1, x.1)) → rank x.1 ≤ rank b.1 := by
  intro x b p
  induction p with
  | nil _ => intro _ _ _; exact le_rfl
  | @cons x y b e h q ih =>
    intro hF hnd hx
    have he : e ∈ localEdges V E := hF e (by simp [Graph.Walk.edges])
    have hmem : Sym2.map Subtype.val e ∈ E := by
      unfold localEdges at he; exact (Finset.mem_filter.1 he).2
    obtain ⟨z, hzV, hzr, hz⟩ := hE _ hmem
    have hey : e = s(x, y) := h
    rw [hey, Sym2.map_mk] at hz
    obtain ⟨_, hlt, _⟩ := hpar z hzV hzr
    rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · 
      have hq : ∀ e' ∈ q.edges, Sym2.map Subtype.val e' ≠ s(par y.1, y.1) := by
        intro e' he' heq
        have : e' = e := by
          apply Sym2.map.injective Subtype.val_injective
          rw [heq, hey, Sym2.map_mk, h1, h2]
        simp only [Graph.Walk.edges, List.nodup_cons] at hnd
        exact hnd.1 (this ▸ he')
      have := ih (fun e' he' => hF e' (by simp [Graph.Walk.edges, he'])) (List.nodup_cons.1 hnd).2 hq
      rw [h2] at this; rw [h1]; omega
    · exfalso
      apply hx e (by simp [Graph.Walk.edges])
      rw [hey, Sym2.map_mk, h1, h2, Sym2.eq_swap]
theorem solution {n : ℕ} (V : Finset (Fin n)) (E : Finset (Sym2 (Fin n)))
    (root : Fin n) (hroot : root ∈ V) (rank : Fin n → ℕ) (par : Fin n → Fin n)
    (hpar : ∀ y ∈ V, y ≠ root → par y ∈ V ∧ rank (par y) < rank y ∧ s(par y, y) ∈ E)
    (hE : ∀ e ∈ E, ∃ y ∈ V, y ≠ root ∧ e = s(par y, y)) :
    IsTree (⟨V, E⟩ : MetricTree n) := by
  classical
  refine ⟨⟨root, hroot⟩, ?_, ?_, ?_⟩
  · intro e he x hx
    obtain ⟨y, hyV, hyr, rfl⟩ := hE e he
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact (hpar y hyV hyr).1
    · exact hyV
  · 
    have toRoot : ∀ k, ∀ y (hy : y ∈ V), rank y = k →
        ∃ p : (completeGraph V).Walk ⟨y, hy⟩ ⟨root, hroot⟩, ∀ e ∈ p.edges, e ∈ localEdges V E := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro y hy hk
        by_cases hyr : y = root
        · subst hyr
          exact ⟨.nil _, by simp [Graph.Walk.edges]⟩
        · obtain ⟨hpV, hlt, hpE⟩ := hpar y hy hyr
          obtain ⟨q, hq⟩ := ih (rank (par y)) (hk ▸ hlt) (par y) hpV rfl
          refine ⟨.cons s(⟨y, hy⟩, ⟨par y, hpV⟩) rfl q, ?_⟩
          intro e he
          simp only [Graph.Walk.edges, List.mem_cons] at he
          rcases he with rfl | he
          · unfold localEdges
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [Sym2.map_mk, Sym2.eq_swap]; exact hpE
          · exact hq e he
    intro u v
    obtain ⟨p, hp⟩ := toRoot _ u.1 u.2 rfl
    obtain ⟨q, hq⟩ := toRoot _ v.1 v.2 rfl
    refine ⟨wapp p (wrev q), ?_⟩
    intro e he
    rw [wapp_edges, wrev_edges, List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact hp e he
    · exact hq e he
  · 
    rintro ⟨a, p, ⟨hnd, -, hlen⟩, hF⟩
    cases p with
    | nil _ => simp [Graph.Walk.edges] at hlen
    | @cons _ y _ e h q =>
      have he : e ∈ localEdges V E := hF e (by simp [Graph.Walk.edges])
      have hmem : Sym2.map Subtype.val e ∈ E := by
        unfold localEdges at he; exact (Finset.mem_filter.1 he).2
      obtain ⟨z, hzV, hzr, hz⟩ := hE _ hmem
      have hey : e = s(a, y) := h
      rw [hey, Sym2.map_mk] at hz
      obtain ⟨_, hlt, _⟩ := hpar z hzV hzr
      have hnq : e ∉ q.edges := (List.nodup_cons.1 hnd).1
      have hqF : ∀ e' ∈ q.edges, e' ∈ localEdges V E :=
        fun e' he' => hF e' (by simp [Graph.Walk.edges, he'])
      have hqnd : q.edges.Nodup := (List.nodup_cons.1 hnd).2
      have hnoE : ∀ e' ∈ q.edges, Sym2.map Subtype.val e' ≠ s(par z, z) := by
        intro e' he' heq
        have : e' = e := by
          apply Sym2.map.injective Subtype.val_injective
          rw [heq, hey, Sym2.map_mk, hz]
        exact hnq (this ▸ he')
      rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := G_down V E root rank par hpar hE q hqF hqnd (by rw [h2]; exact hnoE)
        rw [h2] at this; rw [h1] at this; omega
      · have := G_down V E root rank par hpar hE (wrev q)
          (by intro e' he'; rw [wrev_edges, List.mem_reverse] at he'; exact hqF e' he')
          (by rw [wrev_edges]; exact List.nodup_reverse.2 hqnd)
          (by intro e' he'; rw [wrev_edges, List.mem_reverse] at he'; rw [h1]; exact hnoE e' he')
        rw [h1] at this; rw [h2] at this; omega

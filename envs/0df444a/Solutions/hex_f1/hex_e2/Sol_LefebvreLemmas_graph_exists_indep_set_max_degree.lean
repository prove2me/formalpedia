-- Prove2me | solution 1 for LefebvreLemmas.graph_exists_indep_set_max_degree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:10:12.08548+00:00
-- url     : https://prove2.me/submissions/7578515d-644b-4854-be92-c1289c543e26

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ Fintype.card V ≤ (G.maxDegree + 1) * S.card := by
  classical
  have hcol : G.Colorable (G.maxDegree + 1) := by
    classical
    let K := Fin (G.maxDegree + 1)
    have aux (s : Finset V) : ∃ f : V → K, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v := by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => 0, by simp⟩
      | @insert a s ha ih =>
        obtain ⟨f, hf⟩ := ih
        have hb : ((G.neighborFinset a).image f).card < (Finset.univ : Finset K).card := by
          have hi := Finset.card_image_le (s := G.neighborFinset a) (f := f)
          have hd := G.degree_le_maxDegree a
          simpa [K, SimpleGraph.degree] using (lt_of_le_of_lt hi (Nat.lt_succ_of_le hd))
        obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
        have hnew (w : V) (hw : G.Adj a w) : c ≠ f w := by
          rintro rfl
          exact hc (Finset.mem_image_of_mem f ((G.mem_neighborFinset _ _).mpr hw))
        refine ⟨fun v => if v = a then c else f v, ?_⟩
        intro u hu v hv huv
        by_cases h₁ : u = a
        · subst u
          simpa [huv.ne.symm] using hnew v huv
        by_cases h₂ : v = a
        · subst v
          simpa [h₁] using (hnew u huv.symm).symm
        simpa [h₁, h₂] using hf u ((Finset.mem_insert.mp hu).resolve_left h₁) v ((Finset.mem_insert.mp hv).resolve_left h₂) huv
    obtain ⟨f, hf⟩ := aux Finset.univ
    exact ⟨SimpleGraph.Coloring.mk f (fun {u v} huv => hf u (Finset.mem_univ _) v (Finset.mem_univ _) huv)⟩
  obtain ⟨C⟩ := hcol
  obtain ⟨S, hS⟩ := SimpleGraph.maximumIndepSet_exists (G := G)
  refine ⟨S, hS.isIndepSet, ?_⟩
  have hα := hS.maximum
  have hb (c : Fin (G.maxDegree + 1)) : (Finset.univ.filter (fun v => C v = c)).card ≤ S.card := by
    apply hα
    intro u hu v hv _
    exact C.not_adj_of_mem_colorClass (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  simpa [Nat.mul_comm] using (Finset.card_le_mul_card_image_of_maps_to (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin (G.maxDegree + 1)))) (f := fun v => C v) (fun _ _ => Finset.mem_univ _) S.card (fun c _ => hb c))

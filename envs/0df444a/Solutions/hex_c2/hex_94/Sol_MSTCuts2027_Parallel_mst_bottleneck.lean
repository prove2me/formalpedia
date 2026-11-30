-- Prove2me | solution 1 for MSTCuts2027.Parallel.mst_bottleneck
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:37:32.191771+00:00
-- url     : https://prove2.me/submissions/f353a901-bdee-4b99-9c50-ef6a2c7c3a61

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Theorems.hex_31.hex_d2.Thm_FlowsNetworks_MultiTerminal_maximal_spanning_subtree_iff

open FlowsNetworks.MultiTerminal MSTCuts2027.Parallel

private theorem walk_crosses {V : Type} [DecidableEq V] {G : SimpleGraph V} (C : Finset V) :
    ∀ {a b : V} (p : G.Walk a b), Separates C a b →
      ∃ x y, s(x, y) ∈ p.edges ∧ Separates C x y := by
  intro a b p
  induction p with
  | nil => intro h; unfold Separates at h; tauto
  | @cons a c b h q ih =>
    intro hs
    by_cases hac : Separates C a c
    · exact ⟨a, c, by simp, hac⟩
    · have : Separates C c b := by unfold Separates at *; tauto
      obtain ⟨x, y, hx, hxy⟩ := ih this
      exact ⟨x, y, by simp [hx], hxy⟩

theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset V → ℝ) (hF : IsSymmetricCutFunction F)
    (T : SimpleGraph V) (hT : IsMaximalSpanningSubtree ⊤ T (capacity F))
    (u v : V) (huv : u ≠ v) (p : T.Walk u v) (hp : p.IsPath) :
    IsLeast (capacity F '' {e | e ∈ p.edges}) (lam F u v) := by
  have hcap : ∀ x y : V, capacity F s(x, y) = lam F x y := fun x y => rfl
  have hconn : (⊤ : SimpleGraph V).Connected := by
    have : Nonempty V := ⟨u⟩
    exact SimpleGraph.connected_top
  have hout : OutOfTreeCondition ⊤ T (capacity F) :=
    (maximal_spanning_subtree_iff ⊤ T hconn (capacity F) hT.1).1 hT
  -- every edge of the path has capacity at least λ(u,v)
  have hlow : ∀ e ∈ p.edges, lam F u v ≤ capacity F e := by
    intro e he
    by_cases hadj : T.Adj u v
    · have huniq := hT.1.2.isAcyclic.path_unique ⟨p, hp⟩
        ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp [huv]⟩
      have hpe : p = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil := congrArg Subtype.val huniq
      subst hpe
      simp at he
      subst he
      exact le_of_eq (hcap u v).symm
    · have := hout u v (by simpa using huv) hadj p hp e he
      rwa [hcap] at this
  -- some edge of the path crosses a (u,v)-mincut
  classical
  have hs : ({C : Finset V | Separates C u v} : Set (Finset V)).Nonempty :=
    ⟨{u}, Or.inl ⟨by simp, by simpa using Ne.symm huv⟩⟩
  obtain ⟨C, hC, hm⟩ := Set.exists_min_image _ F (Set.toFinite _) hs
  have hlamC : lam F u v = F C := by
    unfold lam
    apply le_antisymm
    · exact csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, hC, rfl⟩
    · apply le_csInf (s := F '' {D : Finset V | Separates D u v}) ⟨F C, C, hC, rfl⟩
      rintro y ⟨D, hD, rfl⟩
      exact hm D hD
  obtain ⟨x, y, hxy, hsep⟩ := walk_crosses C p hC
  have hle : lam F x y ≤ F C :=
    csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, hsep, rfl⟩
  refine ⟨⟨s(x, y), hxy, ?_⟩, ?_⟩
  · rw [hcap]
    exact le_antisymm (hlamC ▸ hle) (hcap x y ▸ hlow _ hxy)
  · rintro _ ⟨e, he, rfl⟩
    exact hlow e he

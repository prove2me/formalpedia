-- Prove2me | solution 1 for PCNonBool.proposition_5_11
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:09:45.534105+00:00
-- url     : https://prove2.me/submissions/eab7f7df-66ae-4bfc-b7a4-fdbdcd3eb36e

import Mathlib
import Definitions.hex_f3.hex_f1.Def_PCNonBool_BipGraph
import Definitions.hex_87.hex_cd.Def_PCNonBool_nbrOn
import Definitions.hex_15.hex_c4.Def_PCNonBool_boundaryOn
import Definitions.hex_41.hex_6e.Def_PCNonBool_IsBoundaryExpanderOn
import Definitions.hex_45.hex_cd.Def_PCNonBool_IsBoundaryExpander

open PCNonBool in
theorem solution : ¬ (∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : BipGraph U V) (s Δ : ℕ) (c : ℝ) (hG : IsBoundaryExpander G s Δ c)
    (S : Finset U) (hS : S.card ≤ s),
    (∃ R : U → Finset V, (∀ v ∈ S, R v ⊆ nbrOn G Finset.univ v ∧ c ≤ ((R v).card : ℝ)) ∧
      (S : Set U).PairwiseDisjoint R ∧ S.biUnion R = S.biUnion (nbrOn G Finset.univ)) ∧
    (0 < c → ∃ f : U → V, Set.InjOn f S ∧ ∀ v ∈ S, G.Adj v (f v))) := by
  intro h
  let G : BipGraph Unit Empty := { Adj := fun _ e => e.elim, decAdj := fun _ e => e.elim }
  have hG : IsBoundaryExpander G 0 0 1 := by
    refine ⟨fun i _ => by simp [nbrOn], fun W _ hW => ?_⟩
    have : W = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hW)
    subst this; simp
  obtain ⟨f, -, -⟩ := (h G 0 0 1 hG ∅ (by simp)).2 one_pos
  exact (f ()).elim

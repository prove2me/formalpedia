-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_edge_count__p2m_9ca2ebd3_f99a_4019_8342_a41927f598bc_a3
-- status  : ACCEPTED   (disprove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T15:43:42.807839+00:00
-- url     : https://prove2.me/submissions/76738c96-ba91-477d-aff0-7507d3991627

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn


open WilliamsonShmoys
theorem _root_.solution : ¬ (∀ {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hmax : ∀ (L : SimpleGraph V) [DecidableRel L.Adj],
      HasPlanarDrawingOn L →
      K.edgeFinset ⊆ L.edgeFinset →
      K.edgeFinset = L.edgeFinset)
    (hV : 3 ≤ Fintype.card V), K.edgeFinset.card = 3 * Fintype.card V - 6) := by
  classical
  intro h
  have hcard : (⊤ : SimpleGraph (Fin 5)).edgeSet.ncard = 10 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  let K : SimpleGraph (Fin 5) := ⊤
  letI : DecidableRel K.Adj := Classical.decRel K.Adj
  have hm (L : SimpleGraph (Fin 5)) [DecidableRel L.Adj]
      (_ : WilliamsonShmoys.HasPlanarDrawingOn L) (hle : K.edgeFinset ⊆ L.edgeFinset) :
      K.edgeFinset = L.edgeFinset := by
    have hKL : K ≤ L := SimpleGraph.edgeFinset_subset_edgeFinset.mp hle
    exact SimpleGraph.edgeFinset_inj.mpr (top_le_iff.mp hKL).symm
  have he := @h (Fin 5) inferInstance inferInstance K inferInstance hm (by decide)
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at he
  change (⊤ : SimpleGraph (Fin 5)).edgeSet.ncard = 3 * Fintype.card (Fin 5) - 6 at he
  rw [hcard, Fintype.card_fin] at he
  exact (by decide : ¬ (10 = 3 * 5 - 6)) he


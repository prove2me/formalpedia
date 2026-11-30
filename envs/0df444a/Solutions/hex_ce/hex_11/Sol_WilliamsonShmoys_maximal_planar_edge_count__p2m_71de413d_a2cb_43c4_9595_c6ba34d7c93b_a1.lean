-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_edge_count__p2m_71de413d_a2cb_43c4_9595_c6ba34d7c93b_a1
-- status  : ACCEPTED   (disprove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T15:37:25.391327+00:00
-- url     : https://prove2.me/submissions/0ed8756b-8aa2-47a2-b1d0-b735d9301623

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false
theorem _root_.solution : ¬ (∀ {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V) (hMax : ∀ K : SimpleGraph V, H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = H) (hV : 3 <= Fintype.card V), H.edgeSet.ncard + 6 = 3 * Fintype.card V) := by
  classical
  intro h
  have hm (K : SimpleGraph (Fin 5)) (hk : ⊤ ≤ K)
      (_ : WilliamsonShmoys.HasPlanarDrawingOn K) : K = ⊤ := top_le_iff.mp hk
  have he := @h (Fin 5) inferInstance inferInstance ⊤ hm (by decide)
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at he
  exact (by decide : ¬ (Nat.choose 5 2 + 6 = 3 * 5)) he


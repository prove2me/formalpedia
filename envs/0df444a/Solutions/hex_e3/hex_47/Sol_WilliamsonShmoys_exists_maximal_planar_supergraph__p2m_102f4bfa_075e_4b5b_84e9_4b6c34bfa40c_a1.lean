-- Prove2me | solution 1 for WilliamsonShmoys.exists_maximal_planar_supergraph__p2m_102f4bfa_075e_4b5b_84e9_4b6c34bfa40c_a1
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T11:25:04.690307+00:00
-- url     : https://prove2.me/submissions/9342fd47-8ea7-405e-9dd6-4214d3f5bea3

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lemmas
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn


theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hN : WilliamsonShmoys.HasPlanarDrawingOn N) :
    ∃ P : SimpleGraph V,
      (∀ u v, N.Adj u v → P.Adj u v) ∧
      WilliamsonShmoys.HasPlanarDrawingOn P ∧
      (∀ Q : SimpleGraph V,
        (∀ u v, P.Adj u v → Q.Adj u v) →
        WilliamsonShmoys.HasPlanarDrawingOn Q →
        Q.edgeSet.ncard ≤ P.edgeSet.ncard) := by
  classical
  let graphs : Set (SimpleGraph V) := {P | N ≤ P ∧ WilliamsonShmoys.HasPlanarDrawingOn P}
  have hfinite : graphs.Finite := Set.toFinite _
  obtain ⟨P, hp, hmax⟩ := graphs.exists_max_image
    (fun Q => Q.edgeSet.ncard) hfinite ⟨N, le_rfl, hN⟩
  change N ≤ P ∧ WilliamsonShmoys.HasPlanarDrawingOn P at hp
  refine ⟨P, hp.1, hp.2, ?_⟩
  intro Q hQ hdraw
  exact hmax Q ⟨hp.1.trans hQ, hdraw⟩


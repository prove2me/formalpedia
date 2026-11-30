-- Prove2me | solution 1 for WilliamsonShmoys.planar_triangulation_exists
-- status  : ACCEPTED   (disprove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T11:12:31.686006+00:00
-- url     : https://prove2.me/submissions/549908cb-5ccb-47b4-a850-3dc776a16651

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false
theorem _root_.solution : ¬ (∀ {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V), ∃ T : SimpleGraph V,
      K ≤ T ∧
      WilliamsonShmoys.HasPlanarDrawingOn T ∧
      3 * Fintype.card V = T.edgeSet.ncard + 6) := by
  classical
  intro h
  obtain ⟨T, hT, _, hcount⟩ :=
    @h (Fin 5) inferInstance inferInstance (⊤ : SimpleGraph (Fin 5)) (by decide)
  have htop : T = ⊤ := top_le_iff.mp hT
  subst T
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hcount
  exact (by decide : ¬ (15 = Nat.choose 5 2 + 6)) hcount


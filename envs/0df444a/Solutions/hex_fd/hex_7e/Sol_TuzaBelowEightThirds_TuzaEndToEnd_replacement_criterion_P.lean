-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.replacement_criterion_P
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:14.649559+00:00
-- url     : https://prove2.me/submissions/0f5d70c9-e1cc-4c4e-bb7d-c362b3e1927e

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {Q_J : Finset (Finset V)} {J : Finset V} {x : Finset V → V}
    (hQJ : Q_J ⊆ lt.Q) (hJ : lt.H.IsNClique 3 J)
    (hJ_disj : Disjoint (triEdges J) (packEdges (lt.P \ Q_J)))
    (hx_free : ∀ q ∈ Q_J, x q ∈ freeApices lt q)
    (hx_pw : (Q_J : Set (Finset V)).Pairwise
      (fun q₁ q₂ => Disjoint (triEdges (freePageOf lt.O q₁ (x q₁)))
                             (triEdges (freePageOf lt.O q₂ (x q₂)))))
    (hx_J : ∀ q ∈ Q_J, Disjoint (triEdges (freePageOf lt.O q (x q))) (triEdges J)) :
    False := by
  let F := fun q => freePageOf lt.O q (x q)
  let N' := insert J ((lt.P \ Q_J) ∪ Q_J.image F)
  have hQJ_P : Q_J ⊆ lt.P := hQJ.trans lt.Q_subset_P
  obtain ⟨hN'_pack, hN'_card, hImg_red⟩ :=
    replacement_packing lt Subset.rfl hQJ_P hJ hJ_disj hx_free hx_pw hx_J
  have hF_inj : Set.InjOn F (Q_J : Set (Finset V)) := fun q₁ h1 q₂ h2 hEq => by
    dsimp only [F] at hEq
    exact (mem_freeApices_iff.mp (hx_free q₁ h1)).source_unique
      (hEq ▸ mem_freeApices_iff.mp (hx_free q₂ h2))
  have hsub_Q : (lt.Q \ Q_J) ∪ Q_J.image F ⊆ Q lt.O N' := by
    intro T hT
    rw [mem_Q_iff]
    rw [Finset.mem_union] at hT
    rcases hT with hT1 | hT2
    · rw [Finset.mem_sdiff] at hT1
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨lt.Q_subset_P hT1.1, hT1.2⟩)), (mem_Q_iff.mp hT1.1).2⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hT2), hImg_red T hT2⟩
  have hdisj_Q : Disjoint (lt.Q \ Q_J) (Q_J.image F) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
    have hF := mem_freeApices_iff.mp (hx_free q hq)
    have hne : (triEdges (F q)).Nonempty := triEdges_nonempty_of_card_three hF.2.1.card_eq
    obtain ⟨e, he⟩ := hne
    exact Finset.disjoint_left.mp
      (hF.disjoint_packEdges_sdiff lt.Q_subset_K hq) he
      (mem_packEdges_iff.mpr ⟨F q, h1, he⟩)
  have hQ_ge : (Q lt.O lt.P).card ≤ (Q lt.O N').card := by
    have hle1 : ((lt.Q \ Q_J) ∪ Q_J.image F).card ≤ (Q lt.O N').card :=
      Finset.card_le_card hsub_Q
    have hleQ : Q_J.card ≤ lt.Q.card := Finset.card_le_card hQJ
    rw [Finset.card_union_of_disjoint hdisj_Q, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hQJ, Finset.card_image_of_injOn hF_inj] at hle1
    dsimp only [LexTriple.Q] at hle1 hleQ
    omega
  have hv : ValidTriple G lt.O lt.A N' :=
    ⟨lt.valid.O_pack, lt.valid.A_pack, lt.valid.A_one_blue, hN'_pack⟩
  have hQ_le := lt.max_Q lt.O lt.A N' hv rfl rfl
  have hQ_eq : (Q lt.O N').card = (Q lt.O lt.P).card := by omega
  have hP_le := lt.max_P lt.O lt.A N' hv rfl rfl hQ_eq
  change N'.card = lt.P.card + 1 at hN'_card
  omega

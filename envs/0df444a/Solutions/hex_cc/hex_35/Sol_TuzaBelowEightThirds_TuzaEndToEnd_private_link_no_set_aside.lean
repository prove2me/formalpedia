-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.private_link_no_set_aside
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:42:43.727748+00:00
-- url     : https://prove2.me/submissions/425f7be5-247f-4a3b-bde9-a13b519060e1

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Theorems.hex_10.hex_54.Thm_TuzaBelowEightThirds_TuzaEndToEnd_source_meets_at_most_one_paired_root
import Theorems.hex_15.hex_46.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapO_pack
import Theorems.hex_4e.hex_16.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapO_card
import Theorems.hex_dc.hex_1f.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapA_card
import Theorems.hex_a1.hex_ef.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapA_one_blue
import Theorems.hex_67.hex_a8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swap_preserves_H_tri
import Theorems.hex_7c.hex_e8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_meets_source_iff_blue
import Theorems.hex_8f.hex_20.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_after_swap
import Theorems.hex_08.hex_2c.Thm_TuzaBelowEightThirds_TuzaEndToEnd_untouched_boundary_source_and_free_page
import Theorems.hex_cb.hex_e3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_source_checkTris

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {Theta : Finset V}
    (hTheta : IsSetAsideBoundary G lt.O lt.A lt.P Theta) :
    ¬ IsPrivateSource lt (boundarySource lt.O lt.P Theta) := by
  intro hpriv
  set q := boundarySource lt.O lt.P Theta
  set R' := posOfBoundary lt.O lt.A Theta
  have hTb : IsBoundaryTri G lt.O lt.A lt.P Theta := hTheta.1
  have hR'_unt : R' ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P) := hTheta.2.1
  have hR'p : R' ∈ pairedRoots lt.O lt.A := untouchedPairedRoots_subset _ _ _ hR'_unt
  have hlink : q ∈ links lt.O lt.A (Q lt.O lt.P) := hTheta.2.2
  have hspec := untouched_boundary_source_and_free_page lt hTb hR'_unt
  have hqQ : q ∈ lt.Q := hspec.1
  -- Extract private source geometry and orient (a, b) so s(a, z) lies on q's touched paired root R
  obtain ⟨_, J0, hJ0, hcs0⟩ := hpriv
  obtain ⟨_, a0, b0, z, x, hab0, haz0, hbz0, hax0, hbx0, hzx,
    hq_eq0, hbase0, hgates0, hverts0, _, _, hfree0, _, _, _, hred_zx, hzx_unocc⟩ :=
    one_gate_private_exists hJ0 hcs0
  obtain ⟨R, hRp, hqR⟩ := (mem_links_iff.mp hlink).2
  rw [Finset.not_disjoint_iff] at hqR
  obtain ⟨eg, heg_q, heg_R⟩ := hqR
  have heg_gate : eg ∈ sourceGates lt.O q :=
    Finset.mem_inter.mpr ⟨heg_q, mem_packEdges_iff.mpr ⟨R, pairedRoots_subset _ _ hRp, heg_R⟩⟩
  rw [hgates0, Finset.mem_insert, Finset.mem_singleton] at heg_gate
  have horient : ∃ a b : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ x ∧ b ≠ x ∧
      q = {a, b, z} ∧ sourceBaseSet lt.O q = {s(a, b)} ∧
      sourceGates lt.O q = {s(a, z), s(b, z)} ∧ sourceBaseVerts lt.O q = {a, b} ∧
      s(a, z) ∈ triEdges R := by
    rcases heg_gate with h | h
    · exact ⟨a0, b0, hab0, haz0, hbz0, hax0, hbx0, hq_eq0, hbase0, hgates0, hverts0, h ▸ heg_R⟩
    · refine ⟨b0, a0, hab0.symm, hbz0, haz0, hbx0, hax0, ?_, ?_, ?_, ?_, h ▸ heg_R⟩
      · rw [hq_eq0, Finset.insert_comm]
      · rw [hbase0, Sym2.eq_swap (a := a0) (b := b0)]
      · rw [hgates0, Finset.pair_comm]
      · rw [hverts0, Finset.pair_comm]
  obtain ⟨a, b, hab, haz, hbz, hax, hbx, hq_eq, hbase, hgates, hverts, haz_R⟩ := horient
  have hpriv' : IsPrivateSource lt q := ⟨hqQ, J0, hJ0, hcs0⟩
  have hTa_chk : IsCheckTri lt ({a, z, x} : Finset V) :=
    ((private_source_checkTris hpriv' hab haz hbz hq_eq hbase hgates hverts hfree0
      {a, z, x}).mpr (Or.inl rfl)).1
  have hTb_chk : IsCheckTri lt ({b, z, x} : Finset V) :=
    ((private_source_checkTris hpriv' hab haz hbz hq_eq hbase hgates hverts hfree0
      {b, z, x}).mpr (Or.inr rfl)).1
  have hx_mem : x ∈ freeApices lt q := by rw [hfree0]; simp
  obtain ⟨_, _, _, _, _, _, hax_free, _⟩ := freePage_destruct hq_eq hbase hverts hab hx_mem
  have hTa_E : triEdges ({a, z, x} : Finset V) = {s(a, z), s(a, x), s(z, x)} :=
    triEdges_triple haz hax hzx
  have hTb_E : triEdges ({b, z, x} : Finset V) = {s(b, z), s(b, x), s(z, x)} :=
    triEdges_triple hbz hbx hzx
  -- Identify the edges of Theta: its blue edge e must be s(b, z), and R ≠ R'
  obtain ⟨g, e, rho, hET, _, _, _, hg, ⟨R_u, hRu, heRu⟩, _, hrho, heO, _, _, _, _, _⟩ :=
    hTb.edges_props
  have he_q : e ∈ triEdges q :=
    (boundary_meets_source_iff_blue lt hET hg hrho hqQ).mp hspec.2.1
  have he_gate : e ∈ sourceGates lt.O q := Finset.mem_inter.mpr ⟨he_q, heO⟩
  have hR_ne_R' : R ≠ R' := by
    intro hEq
    have hRt : R ∈ touchedPairedRoots lt.O lt.A (Q lt.O lt.P) :=
      mem_touchedPairedRoots_iff.mpr ⟨hRp, q, hqQ,
        fun hd => Finset.disjoint_left.mp hd
          (sourceGates_subset_triEdges lt.O q (hgates ▸ Finset.mem_insert_self _ _)) haz_R⟩
    exact (Finset.mem_sdiff.mp hR'_unt).2 (hEq ▸ hRt)
  have he_eq : e = s(b, z) := by
    rw [hgates, Finset.mem_insert, Finset.mem_singleton] at he_gate
    rcases he_gate with h | h
    · exfalso
      have hRRu : R = R_u := owner_eq_of_mem_triEdges lt.valid.O_pack
        (pairedRoots_subset _ _ hRp) (unpairedRoots_subset _ _ hRu) haz_R (h ▸ heRu)
      exact (Finset.mem_sdiff.mp hRu).2 (hRRu ▸ hRp)
    · exact h
  subst he_eq
  -- Claim 1: T_a = {a, z, x} is edge-disjoint from R'
  have hTa_disj_R' : Disjoint (triEdges ({a, z, x} : Finset V)) (triEdges R') := by
    rw [hTa_E, Finset.disjoint_left]
    intro ed hed hedR'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hed
    rcases hed with rfl | rfl | rfl
    · exact hR_ne_R' (owner_eq_of_mem_triEdges lt.valid.O_pack
        (pairedRoots_subset _ _ hRp) (pairedRoots_subset _ _ hR'p) haz_R hedR')
    · have hmR : ¬ Disjoint (triEdges ({a, z, x} : Finset V)) (triEdges R) :=
        fun hd => Finset.disjoint_left.mp hd (by rw [hTa_E]; simp) haz_R
      have hmR' : ¬ Disjoint (triEdges ({a, z, x} : Finset V)) (triEdges R') :=
        fun hd => Finset.disjoint_left.mp hd (by rw [hTa_E]; simp) hedR'
      exact hR_ne_R' (source_meets_at_most_one_paired_root lt.valid.O_pack
        (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue
        (isTrianglePacking_singleton hTa_chk.1)
        (fun X hX => by rw [Finset.mem_singleton.mp hX]; exact hTa_chk.2.1)
        (Finset.mem_singleton_self _) hRp hR'p hmR hmR')
    · exact hred_zx (mem_packEdges_iff.mpr ⟨R', pairedRoots_subset _ _ hR'p, hedR'⟩)
  -- Claim 2: T_a = {a, z, x} is edge-disjoint from Theta
  have hTa_disj_Theta : Disjoint (triEdges ({a, z, x} : Finset V)) (triEdges Theta) := by
    rw [hTa_E, Finset.disjoint_left]
    intro ed hed hedTh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hed
    rcases hed with rfl | rfl | rfl
    · rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hedTh
      rcases hedTh with h | h | h
      · exact (Finset.mem_sdiff.mp hg).2
          (h ▸ mem_packEdges_iff.mpr ⟨R, pairedRoots_subset _ _ hRp, haz_R⟩)
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hab h1
        · exact haz h1
      · exact hrho (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_packEdges_iff.mpr ⟨R, pairedRoots_subset _ _ hRp, haz_R⟩))))
    · rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hedTh
      rcases hedTh with h | h | h
      · exact (Finset.mem_sdiff.mp hg).2 (h ▸ (Finset.mem_sdiff.mp hax_free).1)
      · exact (Finset.mem_sdiff.mp hax_free).2
          (h ▸ mem_packEdges_iff.mpr ⟨q, lt.Q_subset_K hqQ,
            sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp)⟩)
      · exact hrho (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mp hax_free).1)))
    · have hne_bz_zx : s(b, z) ≠ s(z, x) := fun h => hred_zx (h ▸ heO)
      have hTh_eq_Tb : Theta = {b, z, x} :=
        eq_of_two_edges_in_tri hTb.1.card_eq hTb_chk.1.card_eq hne_bz_zx
          (by rw [hET]; simp) hedTh (by rw [hTb_E]; simp) (by rw [hTb_E]; simp)
      have hg_in_Tb : g ∈ triEdges ({b, z, x} : Finset V) := hTh_eq_Tb ▸ (by rw [hET]; simp)
      exact Finset.disjoint_left.mp (isNClique_deleteEdges_iff.mp hTb_chk.1).2 hg_in_Tb
        (Finset.mem_sdiff.mp hg).1
  -- Swap R' and A_{R'}, then replace q by {T_a, Theta} to contradict max_Q
  let S : Finset (Finset V) := {R'}
  have hS : S ⊆ pairedRoots lt.O lt.A := Finset.singleton_subset_iff.mpr hR'p
  let O' := swapO lt.O lt.A S
  let A' := swapA lt.O lt.A S
  have hO'_pack : IsTrianglePacking G O' :=
    swapO_pack lt.valid.O_pack lt.valid.A_pack lt.valid.A_one_blue hS
  have hO'_card : O'.card = lt.O.card :=
    swapO_card lt.valid.O_pack lt.valid.A_one_blue hS
  have hA'_pack : IsTrianglePacking G A' :=
    swapA_pack lt.valid.O_pack (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue hS
  have hA'_card : A'.card = lt.A.card :=
    swapA_card lt.valid.O_pack lt.valid.A_one_blue hS
  have hA'_blue : ∀ X ∈ A', blueCount O' X = 1 :=
    swapA_one_blue lt.valid.O_pack (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue hS
  have hR'_avoidQ : ∀ q' ∈ Q lt.O lt.P, Disjoint (triEdges q') (triEdges R') :=
    (mem_untouchedPairedRoots_iff.mp hR'_unt).2
  have hQ_pres : ∀ q' ∈ Q lt.O lt.P,
      (G.deleteEdges (packEdges A' : Set (Sym2 V))).IsNClique 3 q' ∧ redCount O' q' = 1 := by
    intro q' hq'
    have hdisjS : Disjoint (triEdges q') (packEdges S) := by
      rw [packEdges_singleton]; exact hR'_avoidQ q' hq'
    have hp := swap_preserves_H_tri lt.valid.O_pack hS (lt.valid.P_pack.1 q' (Q_subset _ _ hq')) hdisjS
    exact ⟨hp.1, hp.2.2.trans (mem_Q_iff.mp hq').2⟩
  have hTa_pres : (G.deleteEdges (packEdges A' : Set (Sym2 V))).IsNClique 3 ({a, z, x} : Finset V) ∧
      redCount O' ({a, z, x} : Finset V) = 1 := by
    have hdisjS : Disjoint (triEdges ({a, z, x} : Finset V)) (packEdges S) := by
      rw [packEdges_singleton]; exact hTa_disj_R'
    have hp := swap_preserves_H_tri lt.valid.O_pack hS hTa_chk.1 hdisjS
    exact ⟨hp.1, hp.2.2.trans hTa_chk.2.1⟩
  have ⟨hTh_H', hTh_red'⟩ := boundary_after_swap lt hS hTb (Finset.mem_singleton_self R')
  let Q_er := (Q lt.O lt.P).erase q
  have hQer_pack : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V))) Q_er :=
    ⟨fun q' hq' => (hQ_pres q' (Finset.mem_of_mem_erase hq')).1,
      (lt.valid.P_pack.subset ((Finset.erase_subset q _).trans (Q_subset _ _))).2⟩
  have hTh_disj_Qer : Disjoint (triEdges Theta) (packEdges Q_er) := by
    rw [Finset.disjoint_left]
    intro ed hedTh hedQe
    obtain ⟨q', hq'e, hedq'⟩ := mem_packEdges_iff.mp hedQe
    rw [Finset.mem_erase] at hq'e
    exact hq'e.1 (hspec.2.2.2.1 q' hq'e.2 (fun hd => Finset.disjoint_left.mp hd hedTh hedq'))
  have hTa_disj_Qer : Disjoint (triEdges ({a, z, x} : Finset V)) (packEdges Q_er) := by
    rw [hTa_E, Finset.disjoint_left]
    intro ed hedTa hedQe
    obtain ⟨q', hq'e, hedq'⟩ := mem_packEdges_iff.mp hedQe
    rw [Finset.mem_erase] at hq'e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hedTa
    rcases hedTa with rfl | rfl | rfl
    · exact hq'e.1 (owner_eq_of_mem_triEdges lt.Q_pack_G hq'e.2 hqQ hedq'
        (sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp)))
    · exact (Finset.mem_sdiff.mp hax_free).2
        (mem_packEdges_iff.mpr ⟨q', lt.Q_subset_K hq'e.2, hedq'⟩)
    · exact hzx_unocc (mem_packEdges_iff.mpr ⟨q', lt.Q_subset_K hq'e.2, hedq'⟩)
  have hQ1 : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V))) (insert Theta Q_er) :=
    hQer_pack.insert hTh_H' hTh_disj_Qer
  have hTa_disj_Q1 : Disjoint (triEdges ({a, z, x} : Finset V)) (packEdges (insert Theta Q_er)) := by
    rw [packEdges_insert, Finset.disjoint_union_right]
    exact ⟨hTa_disj_Theta, hTa_disj_Qer⟩
  have hQ2 : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V)))
      (insert ({a, z, x} : Finset V) (insert Theta Q_er)) :=
    hQ1.insert hTa_pres.1 hTa_disj_Q1
  have hQ2_all_red : Q O' (insert ({a, z, x} : Finset V) (insert Theta Q_er)) =
      insert ({a, z, x} : Finset V) (insert Theta Q_er) := by
    ext X
    simp only [mem_Q_iff, Finset.mem_insert, and_iff_left_iff_imp]
    rintro (rfl | rfl | hX)
    · exact hTa_pres.2
    · exact hTh_red'
    · exact (hQ_pres X (Finset.mem_of_mem_erase hX)).2
  have hnTh : Theta ∉ Q_er := notMem_of_disjoint_packEdges hTb.1.card_eq hTh_disj_Qer
  have hnTa : ({a, z, x} : Finset V) ∉ insert Theta Q_er :=
    notMem_of_disjoint_packEdges hTa_chk.1.card_eq hTa_disj_Q1
  have hQpos : 1 ≤ (Q lt.O lt.P).card := Finset.card_pos.mpr ⟨q, hqQ⟩
  have hle := lt.max_Q O' A' (insert ({a, z, x} : Finset V) (insert Theta Q_er))
    ⟨hO'_pack, hA'_pack, hA'_blue, hQ2⟩ hO'_card hA'_card
  rw [hQ2_all_red, Finset.card_insert_of_notMem hnTa, Finset.card_insert_of_notMem hnTh,
    Finset.card_erase_of_mem hqQ] at hle
  change (Q lt.O lt.P).card - 1 + 1 + 1 ≤ (Q lt.O lt.P).card at hle
  omega

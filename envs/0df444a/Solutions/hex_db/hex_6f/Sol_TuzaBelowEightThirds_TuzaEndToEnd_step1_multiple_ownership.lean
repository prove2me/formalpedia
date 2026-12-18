-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.step1_multiple_ownership
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:39.557503+00:00
-- url     : https://prove2.me/submissions/d6a6079b-4c77-4769-b284-66945f150735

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
import Theorems.hex_7d.hex_b3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_exchange_marked_packing
import Theorems.hex_a8.hex_73.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tet_destruct_around_face
import Theorems.hex_08.hex_e4.Thm_TuzaBelowEightThirds_TuzaEndToEnd_markCount_le_three

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TetrahedronGeometry

variable {V : Type*} [DecidableEq V]


/-- If a triangle `T` shares two distinct edges with `tetEdges u`, then `T` is a face of `u`. -/
theorem subset_of_two_edges_in_tetEdges {T u : Finset V} {e₁ e₂ : Sym2 V}
    (hT : T.card = 3) (hne : e₁ ≠ e₂)
    (h1T : e₁ ∈ triEdges T) (h2T : e₂ ∈ triEdges T)
    (h1u : e₁ ∈ tetEdges u) (h2u : e₂ ∈ tetEdges u) :
    T ⊆ u := by
  obtain ⟨a, _, b, _, hab, rfl⟩ := mem_triEdges_iff.mp h1T
  obtain ⟨c, _, hac, hbc, hTeq, hEeq⟩ := tri_destruct_of_mem_triEdges hT h1T
  have ha_u : a ∈ u := mem_of_mem_edge_of_mem_triEdges h1u (by simp)
  have hb_u : b ∈ u := mem_of_mem_edge_of_mem_triEdges h1u (by simp)
  rw [hEeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h2T
  have hc_u : c ∈ u := by
    rcases h2T with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact mem_of_mem_edge_of_mem_triEdges h2u (by simp)
    · exact mem_of_mem_edge_of_mem_triEdges h2u (by simp)
  rw [hTeq]
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> assumption


/-- Every face of a `K_4` tetrahedron contains one of its two opposite designated edges. -/
theorem face_contains_desig {u F : Finset V} {e₁ e₂ : Sym2 V}
    (hu : u.card = 4) (hF : F.card = 3) (hFu : F ⊆ u)
    (he₁ : e₁ ∈ tetEdges u) (he₂ : e₂ ∈ tetEdges u)
    (hvd : EdgesVertexDisjoint e₁ e₂) :
    e₁ ∈ triEdges F ∨ e₂ ∈ triEdges F := by
  obtain ⟨a, b, z, x, hab, _, _, _, _, _, _, hFeq, hdes⟩ :=
    tet_destruct_around_face hu hF hFu he₁ he₂ hvd
  have habF : s(a, b) ∈ triEdges F := by
    rw [hFeq]
    exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hab⟩
  rcases hdes with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact Or.inl habF
  · exact Or.inr habF


end TetrahedronGeometry


section MarkedPackingDef


end MarkedPackingDef


section OwnershipAndIntersection

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


theorem tri_owner_unique (mp : MarkedPacking G₀) {σ T : Finset V}
    (hσ : σ ∈ mp.M) (hTN : T ∈ mp.N) (hmeet : ¬ Disjoint (triEdges σ) (triEdges T)) :
    triEdges σ ∩ packEdges mp.N = triEdges σ ∩ triEdges T ∧
      (triEdges σ ∩ triEdges T).card = 1 := by
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨e, heσ, heT⟩ := hmeet
  have heInter : e ∈ triEdges σ ∩ packEdges mp.N :=
    Finset.mem_inter.mpr ⟨heσ, mem_packEdges_iff.mpr ⟨T, hTN, heT⟩⟩
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (mp.M_inter_card σ hσ)
  have he_eq : e = e₀ := Finset.mem_singleton.mp (he₀ ▸ heInter)
  subst he_eq
  have hEq : triEdges σ ∩ packEdges mp.N = triEdges σ ∩ triEdges T := by
    ext f
    constructor
    · intro hf
      rw [he₀, Finset.mem_singleton] at hf
      subst hf
      exact Finset.mem_inter.mpr ⟨heσ, heT⟩
    · intro hf
      rw [Finset.mem_inter] at hf
      exact Finset.mem_inter.mpr ⟨hf.1, mem_packEdges_iff.mpr ⟨T, hTN, hf.2⟩⟩
  exact ⟨hEq, hEq ▸ mp.M_inter_card σ hσ⟩


/-- Mixed-type single-edge intersection (Appendix C, paragraph after Definition C.1):
a triangle mark `σ ∈ mp.M` and a tetrahedral mark `u ∈ mp.U` share at most one edge. -/
theorem tri_tet_inter_card_le_one (mp : MarkedPacking G₀) {σ : Finset V} {u : TetData V}
    (hσ : σ ∈ mp.M) (hu : u ∈ mp.U) :
    (triEdges σ ∩ tetEdges u.verts).card ≤ 1 := by
  by_contra hgt
  have hlt : 1 < (triEdges σ ∩ tetEdges u.verts).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hlt
  rw [Finset.mem_inter] at he₁ he₂
  have hσcard : σ.card = 3 := (mp.M_packing.1 σ hσ).card_eq
  have hσsub : σ ⊆ u.verts :=
    subset_of_two_edges_in_tetEdges hσcard hne he₁.1 he₂.1 he₁.2 he₂.2
  have hdes := face_contains_desig (mp.U_clique u hu).card_eq hσcard hσsub
    (mp.U_desig1_mem u hu) (mp.U_desig2_mem u hu) (mp.U_desig_vdisj u hu)
  rcases hdes with h1 | h2
  · exact mp.U_desig1_notMem_M u hu (mem_packEdges_iff.mpr ⟨σ, hσ, h1⟩)
  · exact mp.U_desig2_notMem_M u hu (mem_packEdges_iff.mpr ⟨σ, hσ, h2⟩)


end OwnershipAndIntersection


section GeneralExchange

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end GeneralExchange


section Step1

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


 theorem disjoint_triMark_packEdges_sdiff_owner (mp : MarkedPacking G₀)
    {T σ : Finset V} (hTN : T ∈ mp.N) (hσ : σ ∈ triMarksOf mp T) :
    Disjoint (triEdges σ) (packEdges (mp.N \ {T})) := by
  rw [mp.N_packing.packEdges_sdiff (Finset.singleton_subset_iff.mpr hTN), packEdges_singleton]
  rw [triMarksOf, Finset.mem_filter] at hσ
  have hEq := (tri_owner_unique mp hσ.1 hTN hσ.2).1
  rw [Finset.disjoint_left]
  intro e heσ heDiff
  rw [Finset.mem_sdiff] at heDiff
  have heInter : e ∈ triEdges σ ∩ packEdges mp.N := Finset.mem_inter.mpr ⟨heσ, heDiff.1⟩
  rw [hEq, Finset.mem_inter] at heInter
  exact heDiff.2 heInter.2


end Step1


section Step2

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end Step2


section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]


end MainTheorems

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

theorem solution (mp : MarkedPacking G₀) {T : Finset V}
    (hTN : T ∈ mp.N) (hge : 2 ≤ markCount mp T) :
    ∃ mp' : MarkedPacking G₀,
      mp'.N.card = mp.N.card + 1 ∧
      mp.M.card + mp.U.card ≤ mp'.M.card + mp'.U.card + 7 := by
  have hmc3 : markCount mp T ≤ 3 := markCount_le_three mp hTN
  have hXsub : ({T} : Finset (Finset V)) ⊆ mp.N := Finset.singleton_subset_iff.mpr hTN
  by_cases hM2 : 2 ≤ (triMarksOf mp T).card
  · -- Case 1a: `T` owns at least two triangle marks `σ₁, σ₂`
    obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (triMarksOf mp T).card)
    have hσ₁M : σ₁ ∈ mp.M := (Finset.mem_filter.mp hσ₁).1
    have hσ₂M : σ₂ ∈ mp.M := (Finset.mem_filter.mp hσ₂).1
    let I : Finset (Finset V) := {σ₁, σ₂}
    have hI_pack : IsTrianglePacking G₀ I := by
      apply mp.M_packing.subset
      intro σ hσ
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl <;> assumption
    have hI_card : I.card = ({T} : Finset (Finset V)).card + 1 := by
      rw [Finset.card_pair hne, Finset.card_singleton]
    have hI_disj : Disjoint (packEdges I) (packEdges (mp.N \ {T})) := by
      rw [show packEdges I = triEdges σ₁ ∪ triEdges σ₂ by simp [I, packEdges_insert]]
      exact Finset.disjoint_union_left.mpr
        ⟨disjoint_triMark_packEdges_sdiff_owner mp hTN hσ₁,
         disjoint_triMark_packEdges_sdiff_owner mp hTN hσ₂⟩
    let F_owned : Finset (Sym2 V) := packEdges I \ packEdges mp.N
    have hF_owned_mem : ∀ e ∈ F_owned,
        e ∈ packEdges (triMarksOwnedBy mp {T}) ∨ e ∈ tetPackEdges (tetMarksOwnedBy mp {T}) := by
      intro e he
      left
      rw [triMarksOwnedBy_singleton]
      have heI : e ∈ packEdges I := (Finset.mem_sdiff.mp he).1
      obtain ⟨σ, hσI, heσ⟩ := mem_packEdges_iff.mp heI
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hσI
      rcases hσI with hEq | hEq
      · exact mem_packEdges_iff.mpr ⟨σ₁, hσ₁, hEq ▸ heσ⟩
      · exact mem_packEdges_iff.mpr ⟨σ₂, hσ₂, hEq ▸ heσ⟩
    have hF_card : F_owned.card ≤ 4 := by
      have hEq : F_owned = (triEdges σ₁ \ packEdges mp.N) ∪ (triEdges σ₂ \ packEdges mp.N) := by
        simp [F_owned, I, packEdges_insert, Finset.union_sdiff_distrib]
      rw [hEq]
      calc
        ((triEdges σ₁ \ packEdges mp.N) ∪ (triEdges σ₂ \ packEdges mp.N)).card
            ≤ (triEdges σ₁ \ packEdges mp.N).card + (triEdges σ₂ \ packEdges mp.N).card :=
          Finset.card_union_le _ _
        _ = 2 + 2 := by rw [card_sdiff_packEdges_of_mem_M mp hσ₁M, card_sdiff_packEdges_of_mem_M mp hσ₂M]
        _ = 4 := rfl
    obtain ⟨mp', hN', hloss⟩ := exchange_marked_packing mp (F_owned := F_owned) (F_other := ∅)
      hXsub hI_pack hI_card hI_disj Finset.subset_union_left hF_owned_mem
    rw [triMarksOwnedBy_singleton, tetMarksOwnedBy_singleton] at hloss
    simp only [Finset.card_empty, Nat.mul_zero, Nat.add_zero] at hloss
    exact ⟨mp', hN', by unfold markCount at hmc3; omega⟩
  · -- Case 1b: `T` owns one triangle mark `σ` and one tetrahedron `u`
    have hU_le := card_tetMarksOf_le_one mp hTN
    have hM1 : (triMarksOf mp T).card = 1 := by unfold markCount at hge; omega
    have hU1 : (tetMarksOf mp T).card = 1 := by unfold markCount at hge; omega
    obtain ⟨σ, hσ_eq⟩ := Finset.card_eq_one.mp hM1
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hU1
    have hσ_mem : σ ∈ triMarksOf mp T := hσ_eq ▸ Finset.mem_singleton_self σ
    have hu_mem : u ∈ tetMarksOf mp T := hu_eq ▸ Finset.mem_singleton_self u
    have hσM : σ ∈ mp.M := (Finset.mem_filter.mp hσ_mem).1
    have huU : u ∈ mp.U := (Finset.mem_filter.mp hu_mem).1
    obtain ⟨huOwner, hTsub⟩ := tet_owner_unique mp huU hTN (Finset.mem_filter.mp hu_mem).2
    obtain ⟨a, b, z, x, hab, haz, hax, hbz, hbx, hzx, huverts, hTeq, hdes⟩ :=
      tet_destruct_around_face (mp.U_clique u huU).card_eq (mp.N_packing.1 T hTN).card_eq hTsub
        (mp.U_desig1_mem u huU) (mp.U_desig2_mem u huU) (mp.U_desig_vdisj u huU)
    have hab_notM : s(a, b) ∉ packEdges mp.M := by
      rcases hdes with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ mp.U_desig1_notMem_M u huU
      · exact h2 ▸ mp.U_desig2_notMem_M u huU
    -- Insert `σ` together with the face `T_U = {a, b, x}` containing `s(a, b)`
    let T_U : Finset V := {a, b, x}
    have hTU_card : T_U.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbx]
      · simp [hab, hax]
    have hTU_sub : T_U ⊆ u.verts := by
      rw [huverts]
      intro v hv
      simp only [T_U, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hTU_tri : G₀.IsNClique 3 T_U :=
      isNClique_three_of_subset_four (mp.U_clique u huU) hTU_sub hTU_card
    have hTU_edges : triEdges T_U = {s(a, b), s(a, x), s(b, x)} :=
      triEdges_triple hab hax hbx
    have hT_edges : triEdges T = {s(a, b), s(a, z), s(b, z)} :=
      hTeq ▸ triEdges_triple hab haz hbz
    -- `T_U` and `σ` are edge-disjoint (via mixed-type single-edge intersection)
    have hdisj_σ_TU : Disjoint (triEdges σ) (triEdges T_U) := by
      obtain ⟨e₁, he₁σ, he₁T⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hσ_mem).2
      have he₁u : e₁ ∈ tetEdges u.verts := triEdges_subset_tetEdges hTsub he₁T
      have he₁_notTU : e₁ ∉ triEdges T_U := by
        intro he₁TU
        have he₁_ne_ab : e₁ ≠ s(a, b) := by
          intro heq
          exact hab_notM (mem_packEdges_iff.mpr ⟨σ, hσM, heq ▸ he₁σ⟩)
        rw [hT_edges, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he₁T
        rw [hTU_edges, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he₁TU
        rcases he₁T with h | h | h
        · exact he₁_ne_ab h
        · rcases he₁TU with h' | h' | h'
          · exact he₁_ne_ab h'
          · rw [h, Sym2.eq_iff] at h'
            rcases h' with ⟨_, hzx'⟩ | ⟨h1, _⟩
            · exact hzx hzx'
            · exact hax h1
          · rw [h, Sym2.eq_iff] at h'
            rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hab h1
            · exact hax h1
        · rcases he₁TU with h' | h' | h'
          · exact he₁_ne_ab h'
          · rw [h, Sym2.eq_iff] at h'
            rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hab h1.symm
            · exact hbx h1
          · rw [h, Sym2.eq_iff] at h'
            rcases h' with ⟨_, hzx'⟩ | ⟨h1, _⟩
            · exact hzx hzx'
            · exact hbx h1
      rw [Finset.disjoint_left]
      intro e heσ heTU
      have heu : e ∈ tetEdges u.verts := triEdges_subset_tetEdges hTU_sub heTU
      have hene : e ≠ e₁ := fun heq => he₁_notTU (heq ▸ heTU)
      have hcard_le := tri_tet_inter_card_le_one mp hσM huU
      have hpair_sub : ({e, e₁} : Finset (Sym2 V)) ⊆ triEdges σ ∩ tetEdges u.verts := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨heσ, heu⟩
        · exact Finset.mem_inter.mpr ⟨he₁σ, he₁u⟩
      have hle2 := Finset.card_le_card hpair_sub
      rw [Finset.card_pair hene] at hle2
      omega
    have hσ_ne_TU : σ ≠ T_U := by
      intro hEq
      obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three hTU_card
      exact Finset.disjoint_left.mp hdisj_σ_TU (hEq ▸ he) he
    let I : Finset (Finset V) := {σ, T_U}
    have hI_pack : IsTrianglePacking G₀ I := by
      refine ⟨?_, ?_⟩
      · intro S hS
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with hEq | hEq
        · exact hEq ▸ mp.M_packing.1 σ hσM
        · exact hEq ▸ hTU_tri
      · intro S₁ h1 S₂ h2 hne
        simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (hne rfl).elim
        · exact hdisj_σ_TU
        · exact hdisj_σ_TU.symm
        · exact (hne rfl).elim
    have hI_card : I.card = ({T} : Finset (Finset V)).card + 1 := by
      rw [Finset.card_pair hσ_ne_TU, Finset.card_singleton]
    have hTU_disj_rem : Disjoint (triEdges T_U) (packEdges (mp.N \ {T})) := by
      rw [mp.N_packing.packEdges_sdiff hXsub, packEdges_singleton, Finset.disjoint_left]
      intro e heTU heDiff
      rw [Finset.mem_sdiff] at heDiff
      have heu : e ∈ tetEdges u.verts := triEdges_subset_tetEdges hTU_sub heTU
      have heT : e ∈ triEdges T := huOwner ▸ Finset.mem_inter.mpr ⟨heu, heDiff.1⟩
      exact heDiff.2 heT
    have hI_disj : Disjoint (packEdges I) (packEdges (mp.N \ {T})) := by
      rw [show packEdges I = triEdges σ ∪ triEdges T_U by simp [I, packEdges_insert]]
      exact Finset.disjoint_union_left.mpr
        ⟨disjoint_triMark_packEdges_sdiff_owner mp hTN hσ_mem, hTU_disj_rem⟩
    let F_owned : Finset (Sym2 V) := packEdges I \ packEdges mp.N
    have hF_owned_mem : ∀ e ∈ F_owned,
        e ∈ packEdges (triMarksOwnedBy mp {T}) ∨ e ∈ tetPackEdges (tetMarksOwnedBy mp {T}) := by
      intro e he
      have heI : e ∈ packEdges I := (Finset.mem_sdiff.mp he).1
      obtain ⟨S, hSI, heS⟩ := mem_packEdges_iff.mp heI
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hSI
      rcases hSI with hEq | hEq
      · left
        rw [triMarksOwnedBy_singleton]
        exact mem_packEdges_iff.mpr ⟨σ, hσ_mem, hEq ▸ heS⟩
      · right
        rw [tetMarksOwnedBy_singleton]
        exact mem_tetPackEdges_iff.mpr ⟨u, hu_mem, triEdges_subset_tetEdges hTU_sub (hEq ▸ heS)⟩
    have hTU_sdiff_card : (triEdges T_U \ packEdges mp.N).card ≤ 2 := by
      have hab_mem_TU : s(a, b) ∈ triEdges T_U := by rw [hTU_edges]; simp
      have hab_mem_N : s(a, b) ∈ packEdges mp.N :=
        mem_packEdges_iff.mpr ⟨T, hTN, by rw [hT_edges]; simp⟩
      have hsub : triEdges T_U \ packEdges mp.N ⊆ (triEdges T_U).erase s(a, b) := by
        intro e he
        rw [Finset.mem_sdiff] at he
        exact Finset.mem_erase.mpr ⟨fun hEq => he.2 (hEq ▸ hab_mem_N), he.1⟩
      calc
        (triEdges T_U \ packEdges mp.N).card
            ≤ ((triEdges T_U).erase s(a, b)).card := Finset.card_le_card hsub
        _ = (triEdges T_U).card - 1 := Finset.card_erase_of_mem hab_mem_TU
        _ = 2 := by rw [card_triEdges_of_card_three hTU_card]
    have hF_card : F_owned.card ≤ 4 := by
      have hEq : F_owned = (triEdges σ \ packEdges mp.N) ∪ (triEdges T_U \ packEdges mp.N) := by
        simp [F_owned, I, packEdges_insert, Finset.union_sdiff_distrib]
      rw [hEq]
      calc
        ((triEdges σ \ packEdges mp.N) ∪ (triEdges T_U \ packEdges mp.N)).card
            ≤ (triEdges σ \ packEdges mp.N).card + (triEdges T_U \ packEdges mp.N).card :=
          Finset.card_union_le _ _
        _ ≤ 2 + 2 := Nat.add_le_add (card_sdiff_packEdges_of_mem_M mp hσM).le hTU_sdiff_card
        _ = 4 := rfl
    obtain ⟨mp', hN', hloss⟩ := exchange_marked_packing mp (F_owned := F_owned) (F_other := ∅)
      hXsub hI_pack hI_card hI_disj Finset.subset_union_left hF_owned_mem
    rw [triMarksOwnedBy_singleton, tetMarksOwnedBy_singleton] at hloss
    simp only [Finset.card_empty, Nat.mul_zero, Nat.add_zero] at hloss
    exact ⟨mp', hN', by unfold markCount at hmc3; omega⟩

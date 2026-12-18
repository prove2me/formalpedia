-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.regional_bound_mu
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:43:54.19503+00:00
-- url     : https://prove2.me/submissions/c2d239a1-3b1e-482d-878a-d135a7fca917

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Theorems.hex_10.hex_54.Thm_TuzaBelowEightThirds_TuzaEndToEnd_source_meets_at_most_one_paired_root
import Theorems.hex_15.hex_46.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapO_pack
import Theorems.hex_4e.hex_16.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapO_card
import Theorems.hex_dc.hex_1f.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapA_card
import Theorems.hex_a1.hex_ef.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapA_one_blue
import Theorems.hex_67.hex_a8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swap_preserves_H_tri
import Theorems.hex_7c.hex_e8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_meets_source_iff_blue
import Theorems.hex_8f.hex_20.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_after_swap
import Theorems.hex_08.hex_2c.Thm_TuzaBelowEightThirds_TuzaEndToEnd_untouched_boundary_source_and_free_page
import Theorems.hex_aa.hex_1e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_regional_bound

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


theorem pairedRoots_swapO_swapA {G : SimpleGraph V} {O A S : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hAb : ∀ T ∈ A, blueCount O T = 1) (hS : S ⊆ pairedRoots O A) :
    (pairedRoots O A \ S) ∪ S.image (outerPageOf O A) ⊆
      pairedRoots (swapO O A S) (swapA O A S) := by
  intro X hX
  rw [Finset.mem_union] at hX
  rcases hX with hR | hI
  · rw [Finset.mem_sdiff] at hR
    refine mem_pairedRoots_iff.mpr ⟨Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨pairedRoots_subset O A hR.1, hR.2⟩), outerPageOf O A X, ?_,
      outerPageOf_meets hR.1⟩
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨outerPageOf_mem hR.1, fun hmem => ?_⟩)
    obtain ⟨R', hR'S, hEq⟩ := Finset.mem_image.mp hmem
    have := outerPageOf_inj hO hAb (hS hR'S) hR.1 hEq
    exact hR.2 (this ▸ hR'S)
  · obtain ⟨R, hRS, rfl⟩ := Finset.mem_image.mp hI
    refine mem_pairedRoots_iff.mpr ⟨Finset.mem_union_right _ hI, R,
      Finset.mem_union_right _ hRS, fun hd => outerPageOf_meets (hS hRS) hd.symm⟩


theorem IsFreePageA.redCount_eq_one {G : SimpleGraph V} {O A P : Finset (Finset V)}
    {q F : Finset V} (hF : IsFreePageA G O A P q F) : redCount O F = 1 := by
  obtain ⟨e, _, heRed, heF, hother⟩ := hF.2
  have hEq : triEdges F \ packEdges O = {e} := by
    ext e'
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨he'F, he'Red⟩
      by_contra hne
      exact he'Red (hother e' he'F hne).1
    · rintro rfl
      exact ⟨heF, heRed⟩
  unfold redCount
  rw [hEq, Finset.card_singleton]


end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


/-- Consequence 1 (Appendix A line 624): distinct untouched positions cannot
share the same boundary source `boundarySource lt.O lt.P T`. -/
theorem distinct_untouched_positions_distinct_sources [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) {T₁ T₂ : Finset V}
    (hT₁ : IsBoundaryTri G lt.O lt.A lt.P T₁) (hT₂ : IsBoundaryTri G lt.O lt.A lt.P T₂)
    (hR₁ : posOfBoundary lt.O lt.A T₁ ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    (hR₂ : posOfBoundary lt.O lt.A T₂ ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P))
    (hRne : posOfBoundary lt.O lt.A T₁ ≠ posOfBoundary lt.O lt.A T₂) :
    boundarySource lt.O lt.P T₁ ≠ boundarySource lt.O lt.P T₂ := by
  intro hEq
  have ⟨_, _, ⟨F, hF⟩, _, hF1⟩ := untouched_boundary_source_and_free_page lt hT₁ hR₁
  have ⟨_, _, _, _, hF2⟩ := untouched_boundary_source_and_free_page lt hT₂ hR₂
  have hm1 : ¬ Disjoint (triEdges F) (triEdges (posOfBoundary lt.O lt.A T₁)) := hF1 F hF
  have hm2 : ¬ Disjoint (triEdges F) (triEdges (posOfBoundary lt.O lt.A T₂)) := hF2 F (hEq ▸ hF)
  have hF_pack : IsTrianglePacking (G.deleteEdges (packEdges lt.A : Set (Sym2 V))) {F} :=
    isTrianglePacking_singleton hF.1
  have hF_red : ∀ x ∈ ({F} : Finset (Finset V)), redCount lt.O x = 1 := fun x hx => by
    rw [Finset.mem_singleton.mp hx]; exact hF.redCount_eq_one
  exact hRne (source_meets_at_most_one_paired_root lt.valid.O_pack
    (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue
    hF_pack hF_red (Finset.mem_singleton_self F)
    (untouchedPairedRoots_subset _ _ _ hR₁) (untouchedPairedRoots_subset _ _ _ hR₂) hm1 hm2)


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {M : Finset (Finset V × Sym2 V)}
    (hM : IsBipMatching (auxBipRel G lt.O lt.A lt.P) M) :
    tau G + lt.A.card + (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card + M.card ≤
      3 * lt.O.card := by
  classical
  let Qs := Q lt.O lt.P
  -- Choose one representative non-link boundary triangle rep(p) for each p = (R, rho) ∈ M.
  let rep : Finset V × Sym2 V → Finset V := fun p =>
    if h : ∃ T ∈ triFinset G, IsBoundaryTri G lt.O lt.A lt.P T ∧ posOfBoundary lt.O lt.A T = p.1 ∧
        p.2 ∈ triEdges T ∧ p.2 ∉ E_init G lt.O lt.A (Q lt.O lt.P) ∧
        boundarySource lt.O lt.P T ∉ links lt.O lt.A (Q lt.O lt.P)
    then Classical.choose h else ∅
  have hrep : ∀ p ∈ M,
      IsBoundaryTri G lt.O lt.A lt.P (rep p) ∧
      posOfBoundary lt.O lt.A (rep p) = p.1 ∧
      p.2 ∈ triEdges (rep p) ∧
      p.2 ∉ E_init G lt.O lt.A Qs ∧
      boundarySource lt.O lt.P (rep p) ∉ links lt.O lt.A Qs := by
    intro p hp
    have hex := (hM.1 p hp).2
    have hspec := Classical.choose_spec hex
    simpa only [rep, hex, ↓reduceDIte] using hspec.2
  let S : Finset (Finset V) := M.image Prod.fst
  have hS_unt : S ⊆ untouchedPairedRoots lt.O lt.A Qs := by
    intro R hR
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hR
    exact (hM.1 p hpM).1
  have hS_paired : S ⊆ pairedRoots lt.O lt.A := hS_unt.trans (untouchedPairedRoots_subset _ _ _)
  have hS_card : S.card = M.card :=
    Finset.card_image_of_injOn (fun p hp q hq hEq => hM.2.1 p hp q hq hEq)
  let O' := swapO lt.O lt.A S
  let A' := swapA lt.O lt.A S
  have hO'_pack : IsTrianglePacking G O' :=
    swapO_pack lt.valid.O_pack lt.valid.A_pack lt.valid.A_one_blue hS_paired
  have hO'_card : O'.card = lt.O.card :=
    swapO_card lt.valid.O_pack lt.valid.A_one_blue hS_paired
  have hA'_pack : IsTrianglePacking G A' :=
    swapA_pack lt.valid.O_pack (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue hS_paired
  have hA'_card : A'.card = lt.A.card :=
    swapA_card lt.valid.O_pack lt.valid.A_one_blue hS_paired
  have hA'_blue : ∀ X ∈ A', blueCount O' X = 1 :=
    swapA_one_blue lt.valid.O_pack (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue hS_paired
  let Q_rem : Finset (Finset V) := M.image (fun p => boundarySource lt.O lt.P (rep p))
  let Q_new : Finset (Finset V) := M.image rep
  let Q' : Finset (Finset V) := (Qs \ Q_rem) ∪ Q_new
  -- Show Q' is a packing of 1-red triangles in G.deleteEdges (packEdges A') relative to O'.
  have hQ_keep_pres : ∀ q ∈ Qs \ Q_rem,
      (G.deleteEdges (packEdges A' : Set (Sym2 V))).IsNClique 3 q ∧ redCount O' q = 1 := by
    intro q hq
    have hqQ : q ∈ Qs := (Finset.mem_sdiff.mp hq).1
    have hqH := lt.valid.P_pack.1 q (Q_subset _ _ hqQ)
    have hdisjS : Disjoint (triEdges q) (packEdges S) := by
      rw [Finset.disjoint_left]
      intro e heq heS
      obtain ⟨R, hRS, heR⟩ := mem_packEdges_iff.mp heS
      exact Finset.disjoint_left.mp ((mem_untouchedPairedRoots_iff.mp (hS_unt hRS)).2 q hqQ) heq heR
    have hp := swap_preserves_H_tri lt.valid.O_pack hS_paired hqH hdisjS
    exact ⟨hp.1, hp.2.2.trans (mem_Q_iff.mp hqQ).2⟩
  have hQ_new_pres : ∀ T ∈ Q_new,
      (G.deleteEdges (packEdges A' : Set (Sym2 V))).IsNClique 3 T ∧ redCount O' T = 1 := by
    intro T hT
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hT
    have hr := hrep p hpM
    exact boundary_after_swap lt hS_paired hr.1 (hr.2.1.symm ▸ Finset.mem_image_of_mem Prod.fst hpM)
  have hQ'_pack : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V))) Q' := by
    have h1 : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V))) (Qs \ Q_rem) :=
      ⟨fun q hq => (hQ_keep_pres q hq).1,
        (lt.valid.P_pack.subset (Finset.sdiff_subset.trans (Q_subset _ _))).2⟩
    have h2 : IsTrianglePacking (G.deleteEdges (packEdges A' : Set (Sym2 V))) Q_new := by
      refine ⟨fun T hT => (hQ_new_pres T hT).1, ?_⟩
      intro T₁ h1 T₂ h2 hne
      obtain ⟨p₁, hp₁M, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
      obtain ⟨p₂, hp₂M, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
      have hpne : p₁ ≠ p₂ := fun h => hne (h ▸ rfl)
      have hp1_ne : p₁.1 ≠ p₂.1 := fun h => hpne (hM.2.1 p₁ hp₁M p₂ hp₂M h)
      have hp2_ne : p₁.2 ≠ p₂.2 := fun h => hpne (hM.2.2 p₁ hp₁M p₂ hp₂M h)
      have hr₁ := hrep p₁ hp₁M
      have hr₂ := hrep p₂ hp₂M
      obtain ⟨g₁, e₁, rho₁, hET₁, _, _, _, hg₁, _, _, hrho₁, he₁O, he₁NotA, hg₁Ei, he₁Ei, _, _⟩ :=
        hr₁.1.edges_props
      obtain ⟨g₂, e₂, rho₂, hET₂, _, _, _, hg₂, _, _, hrho₂, he₂O, he₂NotA, hg₂Ei, he₂Ei, _, _⟩ :=
        hr₂.1.edges_props
      have hrho1_eq : rho₁ = p₁.2 := by
        have hm := hr₁.2.2.1
        rw [hET₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hr₁.2.2.2.1 (h ▸ hg₁Ei)).elim
        · exact (hr₁.2.2.2.1 (h ▸ he₁Ei)).elim
        · exact h.symm
      have hrho2_eq : rho₂ = p₂.2 := by
        have hm := hr₂.2.2.1
        rw [hET₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hr₂.2.2.2.1 (h ▸ hg₂Ei)).elim
        · exact (hr₂.2.2.2.1 (h ▸ he₂Ei)).elim
        · exact h.symm
      have hpos1_unt : posOfBoundary lt.O lt.A (rep p₁) ∈ untouchedPairedRoots lt.O lt.A Qs :=
        hr₁.2.1.symm ▸ (hM.1 p₁ hp₁M).1
      have hpos2_unt : posOfBoundary lt.O lt.A (rep p₂) ∈ untouchedPairedRoots lt.O lt.A Qs :=
        hr₂.2.1.symm ▸ (hM.1 p₂ hp₂M).1
      have hsrc_ne : boundarySource lt.O lt.P (rep p₁) ≠ boundarySource lt.O lt.P (rep p₂) :=
        distinct_untouched_positions_distinct_sources lt hr₁.1 hr₂.1 hpos1_unt hpos2_unt
          (by rw [hr₁.2.1, hr₂.2.1]; exact hp1_ne)
      have hq1_spec := untouched_boundary_source_and_free_page lt hr₁.1 hpos1_unt
      have hq2_spec := untouched_boundary_source_and_free_page lt hr₂.1 hpos2_unt
      have he1_q1 : e₁ ∈ triEdges (boundarySource lt.O lt.P (rep p₁)) :=
        (boundary_meets_source_iff_blue lt hET₁ hg₁ hrho₁ hq1_spec.1).mp hq1_spec.2.1
      have he2_q2 : e₂ ∈ triEdges (boundarySource lt.O lt.P (rep p₂)) :=
        (boundary_meets_source_iff_blue lt hET₂ hg₂ hrho₂ hq2_spec.1).mp hq2_spec.2.1
      -- Show g₁ ∈ triEdges (outerPageOf p₁.1) and g₂ ∈ triEdges (outerPageOf p₂.1).
      have hg1_AR : g₁ ∈ triEdges (outerPageOf lt.O lt.A p₁.1) := by
        have hm := (posOfBoundary_spec lt hr₁.1).2.1
        rw [hr₁.2.1, Finset.not_disjoint_iff] at hm
        obtain ⟨x, hxT, hxAR⟩ := hm
        have hxA : x ∈ packEdges lt.A :=
          mem_packEdges_iff.mpr ⟨_, outerPageOf_mem (untouchedPairedRoots_subset _ _ _ (hM.1 p₁ hp₁M).1), hxAR⟩
        have hrho1NotA : rho₁ ∉ packEdges lt.A := fun h =>
          hrho₁ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        rw [hET₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl
        · exact hxAR
        · exact (he₁NotA hxA).elim
        · exact (hrho1NotA hxA).elim
      have hg2_AR : g₂ ∈ triEdges (outerPageOf lt.O lt.A p₂.1) := by
        have hm := (posOfBoundary_spec lt hr₂.1).2.1
        rw [hr₂.2.1, Finset.not_disjoint_iff] at hm
        obtain ⟨x, hxT, hxAR⟩ := hm
        have hxA : x ∈ packEdges lt.A :=
          mem_packEdges_iff.mpr ⟨_, outerPageOf_mem (untouchedPairedRoots_subset _ _ _ (hM.1 p₂ hp₂M).1), hxAR⟩
        have hrho2NotA : rho₂ ∉ packEdges lt.A := fun h =>
          hrho₂ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        rw [hET₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl
        · exact hxAR
        · exact (he₂NotA hxA).elim
        · exact (hrho2NotA hxA).elim
      rw [hET₁, hET₂, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · exact hp1_ne (outerPageOf_inj lt.valid.O_pack lt.valid.A_one_blue
          (untouchedPairedRoots_subset _ _ _ (hM.1 p₁ hp₁M).1)
          (untouchedPairedRoots_subset _ _ _ (hM.1 p₂ hp₂M).1)
          (owner_eq_of_mem_triEdges lt.valid.A_pack
            (outerPageOf_mem (untouchedPairedRoots_subset _ _ _ (hM.1 p₁ hp₁M).1))
            (outerPageOf_mem (untouchedPairedRoots_subset _ _ _ (hM.1 p₂ hp₂M).1))
            hg1_AR (h ▸ hg2_AR)))
      · exact (Finset.mem_sdiff.mp hg₁).2 (h ▸ he₂O)
      · exact hrho₂ (h ▸ hg₁Ei)
      · exact (Finset.mem_sdiff.mp hg₂).2 (h.symm ▸ he₁O)
      · exact hsrc_ne (owner_eq_of_mem_triEdges lt.P_pack_G
          (Q_subset _ _ hq1_spec.1) (Q_subset _ _ hq2_spec.1) he1_q1 (h ▸ he2_q2))
      · exact hrho₂ (h ▸ he₁Ei)
      · exact hrho₁ (h.symm ▸ hg₂Ei)
      · exact hrho₁ (h.symm ▸ he₂Ei)
      · exact hp2_ne (hrho1_eq.symm.trans (h.trans hrho2_eq))
    refine h1.union h2 ?_
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨q, hq_keep, hxq⟩ := mem_packEdges_iff.mp hx1
    obtain ⟨T, hT_new, hxT⟩ := mem_packEdges_iff.mp hx2
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hT_new
    rw [Finset.mem_sdiff] at hq_keep
    have hr := hrep p hpM
    have hpos_unt : posOfBoundary lt.O lt.A (rep p) ∈ untouchedPairedRoots lt.O lt.A Qs :=
      hr.2.1.symm ▸ (hM.1 p hpM).1
    have huniq := (untouched_boundary_source_and_free_page lt hr.1 hpos_unt).2.2.2.1
    have hEq := huniq q hq_keep.1 (fun hd => Finset.disjoint_left.mp hd hxT hxq)
    exact hq_keep.2 (hEq ▸ Finset.mem_image_of_mem (fun p' => boundarySource lt.O lt.P (rep p')) hpM)
  have hQ'_red : ∀ q ∈ Q', redCount O' q = 1 := by
    intro q hq
    rw [Finset.mem_union] at hq
    rcases hq with h1 | h2
    · exact (hQ_keep_pres q h1).2
    · exact (hQ_new_pres q h2).2
  -- Show (touchedPairedRoots O A Qs) ∪ S.image (outerPageOf O A) ⊆ touchedPairedRoots O' A' Q'!
  let T_old := touchedPairedRoots lt.O lt.A Qs
  let T_new := S.image (outerPageOf lt.O lt.A)
  have hT_old_sub : T_old ⊆ touchedPairedRoots O' A' Q' := by
    intro R hR
    have hRp : R ∈ pairedRoots lt.O lt.A := touchedPairedRoots_subset _ _ _ hR
    have hR_notS : R ∉ S := fun h => (Finset.mem_sdiff.mp (hS_unt h)).2 hR
    have hRp' : R ∈ pairedRoots O' A' :=
      pairedRoots_swapO_swapA lt.valid.O_pack lt.valid.A_one_blue hS_paired
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hRp, hR_notS⟩))
    obtain ⟨q, hqQ, hmqR⟩ := (mem_touchedPairedRoots_iff.mp hR).2
    have hq_link : q ∈ links lt.O lt.A Qs := mem_links_iff.mpr ⟨hqQ, R, hRp, hmqR⟩
    have hq_not_rem : q ∉ Q_rem := by
      intro hmem
      obtain ⟨p, hpM, hEq⟩ := Finset.mem_image.mp hmem
      exact (hrep p hpM).2.2.2.2 (hEq ▸ hq_link)
    exact mem_touchedPairedRoots_iff.mpr
      ⟨hRp', q, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqQ, hq_not_rem⟩), hmqR⟩
  have hT_new_sub : T_new ⊆ touchedPairedRoots O' A' Q' := by
    intro A_R hAR
    obtain ⟨R, hRS, rfl⟩ := Finset.mem_image.mp hAR
    have hARp' : outerPageOf lt.O lt.A R ∈ pairedRoots O' A' :=
      pairedRoots_swapO_swapA lt.valid.O_pack lt.valid.A_one_blue hS_paired
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hRS))
    obtain ⟨p, hpM, hEqR⟩ := Finset.mem_image.mp hRS
    have hr := hrep p hpM
    have hm := (posOfBoundary_spec lt hr.1).2.1
    rw [hr.2.1, hEqR] at hm
    exact mem_touchedPairedRoots_iff.mpr
      ⟨hARp', rep p, Finset.mem_union_right _ (Finset.mem_image_of_mem rep hpM), hm⟩
  have hdisj_old_new : Disjoint T_old T_new := by
    rw [Finset.disjoint_left]
    intro X h1 h2
    obtain ⟨R, hRS, rfl⟩ := Finset.mem_image.mp h2
    have h1b := lt.valid.A_one_blue _ (outerPageOf_mem (hS_paired hRS))
    have hXO : outerPageOf lt.O lt.A R ∈ lt.O :=
      pairedRoots_subset _ _ (touchedPairedRoots_subset _ _ _ h1)
    have h3b := blueCount_of_mem (lt.valid.O_pack.1 _ hXO).card_eq hXO
    omega
  have hT_new_card : T_new.card = S.card :=
    Finset.card_image_of_injOn (fun R₁ h1 R₂ h2 hEq =>
      outerPageOf_inj lt.valid.O_pack lt.valid.A_one_blue (hS_paired h1) (hS_paired h2) hEq)
  have htouched_ge : T_old.card + M.card ≤ (touchedPairedRoots O' A' Q').card := by
    rw [← hS_card, ← hT_new_card, ← Finset.card_union_of_disjoint hdisj_old_new]
    exact Finset.card_le_card (Finset.union_subset hT_old_sub hT_new_sub)
  have hreg := regional_bound hO'_pack (hO'_card.trans lt.O_card_eq_nu) hA'_pack hA'_blue hQ'_pack hQ'_red
  rw [hO'_card, hA'_card] at hreg
  change tau G + lt.A.card + T_old.card + M.card ≤ 3 * lt.O.card
  omega

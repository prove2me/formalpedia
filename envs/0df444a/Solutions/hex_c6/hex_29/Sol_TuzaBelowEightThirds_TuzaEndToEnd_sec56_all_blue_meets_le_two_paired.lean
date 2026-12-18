-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_all_blue_meets_le_two_paired
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:15.587035+00:00
-- url     : https://prove2.me/submissions/11111f9c-b30b-429d-88a7-ebe9fa63392f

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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} (lt : LexTriple G)
    {T : Finset V} (hT : T ∈ lt.P \ lt.Q) :
    ((pairedRoots lt.O lt.A).filter (fun R => ¬ Disjoint (triEdges T) (triEdges R))).card ≤ 2 := by
  let S := (pairedRoots lt.O lt.A).filter (fun R => ¬ Disjoint (triEdges T) (triEdges R))
  by_contra hgt
  change ¬ S.card ≤ 2 at hgt
  have hge3 : 3 ≤ S.card := by omega
  obtain ⟨Sub3, hSub3_sub, hSub3_card⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨R₁, R₂, R₃, h12, h13, h23, hSub3_eq⟩ := Finset.card_eq_three.mp hSub3_card
  have hR1S : R₁ ∈ S := hSub3_sub (hSub3_eq ▸ by simp)
  have hR2S : R₂ ∈ S := hSub3_sub (hSub3_eq ▸ by simp)
  have hR3S : R₃ ∈ S := hSub3_sub (hSub3_eq ▸ by simp)
  have hR1p : R₁ ∈ pairedRoots lt.O lt.A := (Finset.mem_filter.mp hR1S).1
  have hR2p : R₂ ∈ pairedRoots lt.O lt.A := (Finset.mem_filter.mp hR2S).1
  have hR3p : R₃ ∈ pairedRoots lt.O lt.A := (Finset.mem_filter.mp hR3S).1
  have hR1O : R₁ ∈ lt.O := pairedRoots_subset lt.O lt.A hR1p
  have hR2O : R₂ ∈ lt.O := pairedRoots_subset lt.O lt.A hR2p
  have hR3O : R₃ ∈ lt.O := pairedRoots_subset lt.O lt.A hR3p
  have hm1 : ¬ Disjoint (triEdges T) (triEdges R₁) := (Finset.mem_filter.mp hR1S).2
  have hm2 : ¬ Disjoint (triEdges T) (triEdges R₂) := (Finset.mem_filter.mp hR2S).2
  have hm3 : ¬ Disjoint (triEdges T) (triEdges R₃) := (Finset.mem_filter.mp hR3S).2
  obtain ⟨e₁, he1T, he1R1⟩ := Finset.not_disjoint_iff.mp hm1
  obtain ⟨e₂, he2T, he2R2⟩ := Finset.not_disjoint_iff.mp hm2
  obtain ⟨e₃, he3T, he3R3⟩ := Finset.not_disjoint_iff.mp hm3
  have he12 : e₁ ≠ e₂ := fun h => h12 (owner_eq_of_mem_triEdges lt.valid.O_pack hR1O hR2O he1R1 (h ▸ he2R2))
  have he13 : e₁ ≠ e₃ := fun h => h13 (owner_eq_of_mem_triEdges lt.valid.O_pack hR1O hR3O he1R1 (h ▸ he3R3))
  have he23 : e₂ ≠ e₃ := fun h => h23 (owner_eq_of_mem_triEdges lt.valid.O_pack hR2O hR3O he2R2 (h ▸ he3R3))
  have hTP : T ∈ lt.P := (Finset.mem_sdiff.mp hT).1
  have hTG : G.IsNClique 3 T := lt.P_pack_G.1 T hTP
  have hET_eq : triEdges T = {e₁, e₂, e₃} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    · rw [card_triEdges_of_card_three hTG.card_eq, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [he23]
      · simp [he12, he13]
  let O_rem := ((lt.O.erase R₁).erase R₂).erase R₃
  have hO_rem_sub : O_rem ⊆ lt.O :=
    ((Finset.erase_subset R₃ _).trans (Finset.erase_subset R₂ _)).trans (Finset.erase_subset R₁ _)
  have hO_rem_pack : IsTrianglePacking G O_rem := lt.valid.O_pack.subset hO_rem_sub
  have hT_disj_Orem : Disjoint (triEdges T) (packEdges O_rem) := by
    rw [Finset.disjoint_left]
    intro e heT heO
    obtain ⟨R', hR'mem, heR'⟩ := mem_packEdges_iff.mp heO
    simp only [O_rem, Finset.mem_erase] at hR'mem
    rw [hET_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heT
    rcases heT with rfl | rfl | rfl
    · exact hR'mem.2.2.1 (owner_eq_of_mem_triEdges lt.valid.O_pack hR'mem.2.2.2 hR1O heR' he1R1)
    · exact hR'mem.2.1 (owner_eq_of_mem_triEdges lt.valid.O_pack hR'mem.2.2.2 hR2O heR' he2R2)
    · exact hR'mem.1 (owner_eq_of_mem_triEdges lt.valid.O_pack hR'mem.2.2.2 hR3O heR' he3R3)
  let A₁ := outerPageOf lt.O lt.A R₁
  let A₂ := outerPageOf lt.O lt.A R₂
  let A₃ := outerPageOf lt.O lt.A R₃
  have hA1 : A₁ ∈ lt.A := outerPageOf_mem hR1p
  have hA2 : A₂ ∈ lt.A := outerPageOf_mem hR2p
  have hA3 : A₃ ∈ lt.A := outerPageOf_mem hR3p
  have hA12_ne : A₁ ≠ A₂ := fun h => h12 (outerPageOf_inj lt.valid.O_pack lt.valid.A_one_blue hR1p hR2p h)
  have hA13_ne : A₁ ≠ A₃ := fun h => h13 (outerPageOf_inj lt.valid.O_pack lt.valid.A_one_blue hR1p hR3p h)
  have hA23_ne : A₂ ≠ A₃ := fun h => h23 (outerPageOf_inj lt.valid.O_pack lt.valid.A_one_blue hR2p hR3p h)
  have hA1_Orem : Disjoint (triEdges A₁) (packEdges O_rem) :=
    (outerPageOf_disjoint_O_erase lt.valid.O_pack lt.valid.A_one_blue hR1p).mono_right
      (packEdges_mono ((Finset.erase_subset R₃ _).trans (Finset.erase_subset R₂ _)))
  have hA2_Orem : Disjoint (triEdges A₂) (packEdges O_rem) := by
    have hsub : O_rem ⊆ lt.O.erase R₂ := fun R hR => by
      simp only [O_rem, Finset.mem_erase] at hR
      exact Finset.mem_erase.mpr ⟨hR.2.1, hR.2.2.2⟩
    exact (outerPageOf_disjoint_O_erase lt.valid.O_pack lt.valid.A_one_blue hR2p).mono_right
      (packEdges_mono hsub)
  have hA3_Orem : Disjoint (triEdges A₃) (packEdges O_rem) := by
    have hsub : O_rem ⊆ lt.O.erase R₃ := fun R hR => by
      simp only [O_rem, Finset.mem_erase] at hR
      exact Finset.mem_erase.mpr ⟨hR.1, hR.2.2.2⟩
    exact (outerPageOf_disjoint_O_erase lt.valid.O_pack lt.valid.A_one_blue hR3p).mono_right
      (packEdges_mono hsub)
  have hTA : Disjoint (triEdges T) (packEdges lt.A) :=
    lt.disjoint_packEdges_P_A.mono_left (fun e he => mem_packEdges_iff.mpr ⟨T, hTP, he⟩)
  have hTA1 : Disjoint (triEdges T) (triEdges A₁) :=
    hTA.mono_right (fun e he => mem_packEdges_iff.mpr ⟨A₁, hA1, he⟩)
  have hTA2 : Disjoint (triEdges T) (triEdges A₂) :=
    hTA.mono_right (fun e he => mem_packEdges_iff.mpr ⟨A₂, hA2, he⟩)
  have hTA3 : Disjoint (triEdges T) (triEdges A₃) :=
    hTA.mono_right (fun e he => mem_packEdges_iff.mpr ⟨A₃, hA3, he⟩)
  have hO1 := hO_rem_pack.insert (lt.valid.A_pack.1 A₃ hA3) hA3_Orem
  have hA2_O1 : Disjoint (triEdges A₂) (packEdges (insert A₃ O_rem)) := by
    rw [packEdges_insert, Finset.disjoint_union_right]
    exact ⟨lt.valid.A_pack.2 hA2 hA3 hA23_ne, hA2_Orem⟩
  have hO2 := hO1.insert (lt.valid.A_pack.1 A₂ hA2) hA2_O1
  have hA1_O2 : Disjoint (triEdges A₁) (packEdges (insert A₂ (insert A₃ O_rem))) := by
    rw [packEdges_insert, packEdges_insert, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨lt.valid.A_pack.2 hA1 hA2 hA12_ne, lt.valid.A_pack.2 hA1 hA3 hA13_ne, hA1_Orem⟩
  have hO3 := hO2.insert (lt.valid.A_pack.1 A₁ hA1) hA1_O2
  have hT_O3 : Disjoint (triEdges T) (packEdges (insert A₁ (insert A₂ (insert A₃ O_rem)))) := by
    rw [packEdges_insert, packEdges_insert, packEdges_insert,
      Finset.disjoint_union_right, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨hTA1, hTA2, hTA3, hT_disj_Orem⟩
  have hO4 := hO3.insert hTG hT_O3
  have hnA3 : A₃ ∉ O_rem := notMem_of_disjoint_packEdges (lt.valid.A_pack.1 A₃ hA3).card_eq hA3_Orem
  have hnA2 : A₂ ∉ insert A₃ O_rem :=
    notMem_of_disjoint_packEdges (lt.valid.A_pack.1 A₂ hA2).card_eq hA2_O1
  have hnA1 : A₁ ∉ insert A₂ (insert A₃ O_rem) :=
    notMem_of_disjoint_packEdges (lt.valid.A_pack.1 A₁ hA1).card_eq hA1_O2
  have hnT : T ∉ insert A₁ (insert A₂ (insert A₃ O_rem)) :=
    notMem_of_disjoint_packEdges hTG.card_eq hT_O3
  have hR2_e1 : R₂ ∈ lt.O.erase R₁ := Finset.mem_erase.mpr ⟨h12.symm, hR2O⟩
  have hR3_e2 : R₃ ∈ (lt.O.erase R₁).erase R₂ :=
    Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, hR3O⟩⟩
  have hO_ge3 : 3 ≤ lt.O.card := by
    have hsub : ({R₁, R₂, R₃} : Finset (Finset V)) ⊆ lt.O := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at hc
    · exact hc
    · simp [h23]
    · simp [h12, h13]
  have hle := lt.card_le_O_card hO4
  rw [Finset.card_insert_of_notMem hnT, Finset.card_insert_of_notMem hnA1,
    Finset.card_insert_of_notMem hnA2, Finset.card_insert_of_notMem hnA3,
    Finset.card_erase_of_mem hR3_e2, Finset.card_erase_of_mem hR2_e1,
    Finset.card_erase_of_mem hR1O] at hle
  omega

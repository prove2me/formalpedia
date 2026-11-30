-- Prove2me | solution 1 for Erdos274.Step4.index_ne_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:08.698802+00:00
-- url     : https://prove2.me/submissions/20cd9914-bdc1-4d28-a049-92ceebb820df

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Lean.Elab.Tactic.Omega
public import Definitions.hex_25.hex_fb.Def_Erdos274_KnownCases_Solvable_SmallPrimes
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_43.hex_13.Thm_Erdos274_Group_ExactCovering_cellEquiv_apply
public import Theorems.hex_1b.hex_d5.Thm_Erdos274_Group_ExactCovering_fiberIndex_nonempty
public import Theorems.hex_f1.hex_ad.Thm_Erdos274_Group_ExactCovering_no_properCounterexampleSubpartition_of_solvable_minimality
public import Theorems.hex_bc.hex_64.Thm_Erdos274_Group_ExactCovering_part_eq_top_of_card_eq_one
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.Group.ExactCovering.cellEquiv_apply
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4
open QuotientShadow SevenJoin ExpWeight ApexCharging DivisorWeight PrimeOrder
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] {κ : Type v} [Fintype κ]
namespace Erdos274.Step4
theorem _root_.solution [Finite G] [Group.IsSolvable G] (C : Group.ExactCovering G κ)
    (hinj : Function.Injective fun i ↦ (C.parts i).index)
    (hmin : AllFiniteSolvableGroupsBelowSatisfyHerzogSchonheim.{u, v} (Nat.card G))
    (i : κ) : (C.parts i).index ≠ 2 := by
  classical
  intro h2
  set H := C.parts i with hH
  have hHtop : H ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at h2
    norm_num at h2
  obtain ⟨y, hy⟩ : ∃ y, y ∉ H := by
    by_contra hall
    push Not at hall
    exact hHtop (eq_top_iff.mpr fun y _ ↦ hall y)
  set x := C.reps i * y with hx
  -- the two cosets of `H`
  have hmem : ∀ g : G, g ∈ x • (H : Set G) ↔ g ∉ C.reps i • (H : Set G) := by
    intro g
    rw [mem_leftCoset_iff, mem_leftCoset_iff, SetLike.mem_coe, SetLike.mem_coe, hx,
      mul_inv_rev, mul_assoc, Subgroup.mul_mem_iff_of_index_two h2]
    simp [hy]
  -- the parts meeting `xH` lie inside it, and below `H`
  have hcell : ∀ j : C.FiberIndex H x, C.reps j.1 • (C.parts j.1 : Set G) ⊆ x • (H : Set G) := by
    intro j w hw
    rw [hmem]
    intro hwi
    obtain ⟨z, hzj, hzx⟩ := j.2
    have hji : j.1 ≠ i := by
      rintro hji
      rw [hji] at hzj
      exact (hmem z).mp hzx hzj
    exact Set.disjoint_left.mp (C.disjoint (Set.mem_univ j.1) (Set.mem_univ i) hji) hw hwi
  have hle : ∀ j : C.FiberIndex H x, C.parts j.1 ≤ H := by
    intro j h hh
    have h1 : C.reps j.1 ∈ x • (H : Set G) :=
      hcell j (by rw [mem_leftCoset_iff]; simp)
    have h2' : C.reps j.1 * h ∈ x • (H : Set G) :=
      hcell j (by rw [mem_leftCoset_iff]; simpa using hh)
    rw [mem_leftCoset_iff] at h1 h2'
    have := H.mul_mem (H.inv_mem h1) h2'
    simpa [mul_assoc] using this
  have hidx : ∀ j : C.FiberIndex H x,
      (C.parts j.1).index = H.index * ((C.fiberCover H x).parts j).index := by
    intro j
    change _ = H.index * ((C.parts j.1).subgroupOf H).index
    rw [mul_comm]
    exact (Subgroup.relIndex_mul_index (hle j)).symm
  have hnoti : ∀ j : C.FiberIndex H x, j.1 ≠ i := by
    intro j hji
    obtain ⟨z, hzj, hzx⟩ := j.2
    rw [hji] at hzj
    exact (hmem z).mp hzx hzj
  -- at least two parts meet `xH`
  have hcard : 1 < Fintype.card (C.FiberIndex H x) := by
    by_contra hle1
    have hpos : 0 < Fintype.card (C.FiberIndex H x) :=
      Fintype.card_pos_iff.mpr (C.fiberIndex_nonempty H x)
    have hc1 : Fintype.card (C.FiberIndex H x) = 1 := by omega
    obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp hc1
    have h1 : ((C.fiberCover H x).parts j₀).index = 1 := by
      rw [(C.fiberCover H x).part_eq_top_of_card_eq_one hc1 j₀, Subgroup.index_top]
    have hj : (C.parts j₀.1).index = (C.parts i).index := by
      rw [hidx j₀, h1, h2]
    exact hnoti j₀ (hinj hj)
  exact Group.ExactCovering.no_properCounterexampleSubpartition_of_solvable_minimality C hinj
    hmin ⟨H, C.FiberIndex H x, inferInstance, C.fiberCover H x,
      ⟨Subtype.val, Subtype.val_injective⟩, lt_top_iff_ne_top.mpr hHtop, hcard, hidx⟩
end Erdos274.Step4

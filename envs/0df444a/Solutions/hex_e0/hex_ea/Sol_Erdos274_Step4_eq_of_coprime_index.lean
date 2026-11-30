-- Prove2me | solution 1 for Erdos274.Step4.eq_of_coprime_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:37.180907+00:00
-- url     : https://prove2.me/submissions/42b10d8d-2b85-4c22-bf4e-c24ab0755148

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
public import Theorems.hex_a2.hex_97.Thm_Erdos274_Chamber_exists_mul_of_coprime
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_43.hex_13.Thm_Erdos274_Group_ExactCovering_cellEquiv_apply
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
theorem _root_.solution [Finite G] (C : Group.ExactCovering G κ) {i j : κ}
    (h : Nat.Coprime (C.parts i).index (C.parts j).index) : i = j := by
  by_contra hij
  have h' : Nat.Coprime ((C.parts i).relIndex ⊤) ((C.parts j).relIndex ⊤) := by
    rwa [Subgroup.relIndex_top_right, Subgroup.relIndex_top_right]
  obtain ⟨a, ha, b, hb, hab⟩ := Chamber.exists_mul_of_coprime le_top le_top h'
    (Subgroup.mem_top ((C.reps i)⁻¹ * C.reps j))
  have hz : C.reps i * a = C.reps j * b⁻¹ := by
    calc C.reps i * a = C.reps i * ((C.reps i)⁻¹ * C.reps j) * b⁻¹ := by rw [hab]; group
      _ = C.reps j * b⁻¹ := by group
  have hzi : C.reps i * a ∈ C.reps i • (C.parts i : Set G) := by
    rw [mem_leftCoset_iff]
    simpa using ha
  have hzj : C.reps i * a ∈ C.reps j • (C.parts j : Set G) := by
    rw [hz, mem_leftCoset_iff]
    simpa using (C.parts j).inv_mem hb
  exact Set.disjoint_left.mp (C.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) hzi hzj
end Erdos274.Step4

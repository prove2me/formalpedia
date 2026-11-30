-- Prove2me | solution 1 for APSCounting893.Main.degree_initial_sets_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:19:05.256007+00:00
-- url     : https://prove2.me/submissions/d39b64c1-cc02-4987-935c-1abbcd880225

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def rationalIntegerInterval (s d : ℕ) : Finset ℚ:=
  Finset.univ.image (fun t : Fin (d+1)=>((s+t.val+1 : ℕ) : ℚ))
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma degreeOffset_succ (d : ℕ → ℕ) (i : ℕ) :
    degreeOffset d (i+1)=degreeOffset d i+d i := by
  simp only [degreeOffset,Finset.sum_range_succ]
lemma degreeOffset_mono (d : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    degreeOffset d i ≤ degreeOffset d j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)
lemma degreeInitialSet_injective (d : ℕ → ℕ) (i : ℕ) :
    Function.Injective (fun k : Fin (d i)=>((degreeOffset d i+k.val+1 : ℕ) : ℚ)) := by
  intro k l h
  apply Fin.ext
  have hn : degreeOffset d i+k.val+1=degreeOffset d i+l.val+1:=Nat.cast_injective h
  omega
lemma degreeInitialSet_disjoint_lt (d : ℕ → ℕ) {i j : ℕ} (h : i < j) :
    Disjoint (degreeInitialSet d i) (degreeInitialSet d j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hzi hzj
  obtain ⟨a,ha,haz⟩:=Finset.mem_image.mp hzi
  obtain ⟨b,hb,hbz⟩:=Finset.mem_image.mp hzj
  have he : degreeOffset d i+a.val+1=degreeOffset d j+b.val+1 :=
    Nat.cast_injective (haz.trans hbz.symm)
  have hOffset:=degreeOffset_mono d (Nat.succ_le_of_lt h)
  rw [degreeOffset_succ] at hOffset
  have hDigit:=a.isLt
  omega
lemma degree_initial_sets_properties_proof (d : ℕ → ℕ) :
    (∀ i,(degreeInitialSet d i).card=d i) ∧
    (∀ i j,i≠j → Disjoint (degreeInitialSet d i) (degreeInitialSet d j)) ∧
    (∀ i (k : Fin (d i)),((degreeOffset d i+k.val+1 : ℕ) : ℚ)∈degreeInitialSet d i) ∧
    (∀ n i,i < n → ∀ k : Fin (d i),degreeOffset d i+k.val+1 ≤ degreeOffset d n) ∧
    ∀ i,0 < d i →
      degreeInitialSet d i=rationalIntegerInterval (degreeOffset d i) (d i-1) := by
  classical
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    rw [degreeInitialSet,Finset.card_image_of_injective _ (degreeInitialSet_injective d i),
      Finset.card_univ,Fintype.card_fin]
  · intro i j hij
    obtain h|h:=lt_or_gt_of_ne hij
    · exact degreeInitialSet_disjoint_lt d h
    · exact (degreeInitialSet_disjoint_lt d h).symm
  · intro i k
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  · intro n i hi k
    have hOffset:=degreeOffset_mono d (Nat.succ_le_of_lt hi)
    rw [degreeOffset_succ] at hOffset
    have hDigit:=k.isLt
    omega
  · intro i hi
    have hCount : d i-1+1=d i:=Nat.sub_add_cancel (Nat.succ_le_of_lt hi)
    unfold degreeInitialSet rationalIntegerInterval
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨k,hk,hz⟩:=Finset.mem_image.mp hz
      have hRange : k.val < d i-1+1 := by have hh:=k.isLt;omega
      exact Finset.mem_image.mpr ⟨(⟨k.val,hRange⟩ : Fin (d i-1+1)),Finset.mem_univ _,hz⟩
    · intro hz
      obtain ⟨k,hk,hz⟩:=Finset.mem_image.mp hz
      have hRange : k.val < d i := by have hh:=k.isLt;omega
      exact Finset.mem_image.mpr ⟨(⟨k.val,hRange⟩ : Fin (d i)),Finset.mem_univ _,hz⟩
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution (d : ℕ → ℕ) :
    (∀ i,(degreeInitialSet d i).card=d i) ∧
    (∀ i j,i≠j → Disjoint (degreeInitialSet d i) (degreeInitialSet d j)) ∧
    (∀ i (k : Fin (d i)),((degreeOffset d i+k.val+1 : ℕ) : ℚ)∈degreeInitialSet d i) ∧
    (∀ n i,i < n → ∀ k : Fin (d i),degreeOffset d i+k.val+1 ≤ degreeOffset d n) ∧
    ∀ i,0 < d i →
      degreeInitialSet d i=Finset.univ.image (fun t : Fin (d i-1+1)=>((degreeOffset d i+t.val+1 : ℕ) : ℚ)) := by
  exact degree_initial_sets_properties_proof d

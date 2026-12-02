-- Prove2me | solution 1 for UpperTheory.cohomology_representatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:40:44.393673+00:00
-- url     : https://prove2.me/submissions/13f6730e-9104-434b-8911-d59452da7f8e

import Mathlib
import Definitions.hex_fd.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SlopeTestRemainingChoices
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologyRepresentatives
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Et
namespace UpperTheory
theorem _root_.solution :
    SlopeTestRemainingChoices → ∀ (R : Type) [CommRing R] (I : Cx R) (U : Scheme.{0}) (m n k : ℤ), m + 1 = n → n + 1 = k →
      (∀ z : Sec (I.X n) U, Sec.map (I.d n k) z = 0 → ∃ c, Rep z c) ∧ (∀ c, ∃ z : Sec (I.X n) U, Rep z c) ∧
      (∀ (z : Sec (I.X n) U) c, Rep z c → Sec.map (I.d n k) z = 0 ∧ (c = 0 ↔ ∃ y : Sec (I.X m) U, Sec.map (I.d m n) y = z)) ∧
      (∀ (z z' : Sec (I.X n) U) c c', Rep z c → Rep z' c' → Rep (z + z') (c + c') ∧ Rep (z - z') (c - c') ∧ (c = c' ↔ ∃ y : Sec (I.X m) U, z = z' + Sec.map (I.d m n) y)) ∧
      Rep (0 : Sec (I.X n) U) 0 ∧ ∀ (a : ℕ) (z : Sec (I.X n) U) c, Rep z c → Rep (a • z) (a • c) := by
  intro A R _ I U m n k hmn hnk
  have hrep := A.rep R U I m n k hmn hnk
  have hev := (A.evs R (E := sch.obj U) (I := I) (n := n)).1
  have hvan : ∀ (z : Sec (I.X n) U) c, Rep z c →
      Sec.map (I.d n k) z = 0 ∧ (c = 0 ↔ ∃ y : Sec (I.X m) U, Sec.map (I.d m n) y = z) := by
    rintro z c ⟨α, rfl, rfl⟩
    exact hrep.2 α
  have hadd : ∀ (z z' : Sec (I.X n) U) c c', Rep z c → Rep z' c' → Rep (z + z') (c + c') := by
    rintro z z' c c' ⟨α, rfl, rfl⟩ ⟨β, rfl, rfl⟩
    exact ⟨α + β, CohomologyClass.mk_add α β, (hev α.1 β.1 0 n (by simp) U (𝟙 U)).1⟩
  have hsub : ∀ (z z' : Sec (I.X n) U) c c', Rep z c → Rep z' c' → Rep (z - z') (c - c') := by
    rintro z z' c c' ⟨α, rfl, rfl⟩ ⟨β, rfl, rfl⟩
    exact ⟨α - β, CohomologyClass.mk_sub α β, (hev α.1 β.1 0 n (by simp) U (𝟙 U)).2.1⟩
  have hzero : Rep (0 : Sec (I.X n) U) 0 :=
    ⟨0, CohomologyClass.mk_zero _ _ _, (hev 0 0 0 n (by simp) U (𝟙 U)).2.2.1⟩
  refine ⟨?_, ?_, hvan, ?_, hzero, ?_⟩
  · intro z hz
    obtain ⟨α, h0, -⟩ := hrep.1 z hz
    refine ⟨CohomologyClass.mk α, α, rfl, ?_⟩
    rw [h0]
    change ((I.X n).obj.map (𝟙 (op U))).hom z = z
    rw [CategoryTheory.Functor.map_id]
    rfl
  · intro c
    obtain ⟨α, rfl⟩ := c.mk_surjective
    exact ⟨_, α, rfl, rfl⟩
  · intro z z' c c' h h'
    refine ⟨hadd _ _ _ _ h h', hsub _ _ _ _ h h', ?_⟩
    rw [← sub_eq_zero, (hvan _ _ (hsub _ _ _ _ h h')).2]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [hy]; abel⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [hy]; abel⟩
  · intro a z c h
    induction a with
    | zero => simpa using hzero
    | succ a ih => simpa [succ_nsmul] using hadd _ _ _ _ ih h
end UpperTheory

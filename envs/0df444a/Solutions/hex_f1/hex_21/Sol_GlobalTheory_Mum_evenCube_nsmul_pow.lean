-- Prove2me | solution 1 for GlobalTheory.Mum.evenCube_nsmul_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T08:24:05.948522+00:00
-- url     : https://prove2.me/submissions/3f716948-5795-41b3-a3ce-9ab0ccf27d06

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalDomain
import Definitions.hex_51.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGen
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiScalarsRelationsUpToBaseUnits
import Definitions.hex_f2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiScalarNsmulEqUnitMulPowSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum
theorem _root_.solution {X U : Type*} [AddCommGroup X] [CommGroup U] (κ : X → U)
    (hneg : ∀ x, κ (-x) = κ x)
    (hcube : ∀ x y z, κ (x + y + z) * κ x * κ y * κ z = κ (x + y) * κ (x + z) * κ (y + z))
    (x : X) (n : ℕ) : κ (n • x) = κ x ^ (n ^ 2) := by
  have h0 : κ 0 = 1 := by
    have h := hcube 0 0 0
    simp only [add_zero] at h
    exact mul_left_cancel (a := κ 0 * κ 0 * κ 0) (by rw [_root_.mul_one]; exact h)
  have h2 : κ (x + x) = κ x ^ 4 := by
    have h := hcube x x (-x)
    simp only [add_neg_cancel_right, add_neg_cancel, h0, _root_.mul_one, hneg] at h
    rw [← h]; simp only [pow_succ, pow_zero, _root_.one_mul]
  have key : ∀ n : ℕ, κ (n • x) = κ x ^ (n ^ 2) ∧ κ ((n+1) • x) = κ x ^ ((n+1) ^ 2) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hcube (n • x) x x
      have e1 : (n+1+1) • x = n • x + x + x := by rw [add_smul, add_smul, one_smul]
      have e2 : (n+1) • x = n • x + x := by rw [add_smul, one_smul]
      rw [← e1, ← e2, h2, ih.1, ih.2] at h
      apply mul_right_cancel (b := κ x ^ (n^2) * κ x * κ x)
      rw [← _root_.mul_assoc, ← _root_.mul_assoc, h]
      have e3 : κ x ^ (n^2) * κ x * κ x = κ x ^ (n^2+2) := by
        rw [pow_add]; simp only [pow_succ, pow_zero, _root_.one_mul, _root_.mul_assoc]
      rw [e3, ← pow_add, ← pow_add, ← pow_add]
      congr 1; ring
  exact (key n).1

-- Prove2me | solution 1 for GlobalTheory.Mem.TorsionRam.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:05.293482+00:00
-- url     : https://prove2.me/submissions/5e42a1aa-9038-447f-8cbf-f73496640a96

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
variable {F H M : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Field M] [NumberField M]
  [Algebra F H] [Algebra H M] [Algebra F M] [IsScalarTower F H M] [Algebra F ℂ] [Algebra H ℂ] [Algebra M ℂ]
  [IsScalarTower F M ℂ] [IsScalarTower H M ℂ] [IsScalarTower F H ℂ] (A : WeierstrassCurve F)
  (hsub : ∀ z ∈ torsionCoords (A.baseChange ℂ) 12, ∃ x : M, algebraMap M ℂ x = z)
  (hgen : ∀ T : Subfield M, (∀ a : H, algebraMap H M a ∈ T) →
    (∀ z : M, algebraMap M ℂ z ∈ torsionCoords (A.baseChange ℂ) 12 → z ∈ T) → ∀ z, z ∈ T)
include hsub
open Classical
namespace GlobalTheory.Mem.TorsionRam
theorem _root_.solution {z : M} (hz : algebraMap M ℂ z ∈ torsionCoords (A.baseChange ℂ) 12) :
    ∃ (x y : M) (h : (A.baseChange M).toAffine.Nonsingular x y), 12 • Point.some x y h = 0 ∧ (z = x ∨ z = y) := by
  obtain ⟨x, y, h, h12, hz⟩ := hz
  obtain ⟨x, rfl⟩ := hsub x ⟨x, y, h, h12, Or.inl rfl⟩
  obtain ⟨y, rfl⟩ := hsub y ⟨_, y, h, h12, Or.inr rfl⟩
  have h' : (A.baseChange M).toAffine.Nonsingular x y :=
    (baseChange_nonsingular A.toAffine (f := IsScalarTower.toAlgHom F M ℂ) (algebraMap M ℂ).injective x y).1 h
  refine ⟨x, y, h', ?_, hz.imp (fun e => (algebraMap M ℂ).injective e) (fun e => (algebraMap M ℂ).injective e)⟩
  apply Point.map_injective (W' := A.toAffine) (IsScalarTower.toAlgHom F M ℂ)
  rw [map_nsmul, Point.map_some, _root_.map_zero]
  exact h12
end GlobalTheory.Mem.TorsionRam

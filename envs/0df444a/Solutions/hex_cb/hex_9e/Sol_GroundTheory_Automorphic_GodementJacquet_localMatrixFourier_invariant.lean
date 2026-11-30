-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:23:53.239342+00:00
-- url     : https://prove2.me/submissions/176a2009-be76-4498-a52a-b26318b4df6c

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Theorems.hex_7c.hex_5e.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_mul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (ψ : AddChar F Circle) {K : Subgroup (GL (Fin n) F)}
    (hK0 : ∀ k ∈ K, k ∈ integralGL F n) {Φ : Matrix (Fin n) (Fin n) F → ℂ}
    (hΦK : ∀ k ∈ K, ∀ X, Φ ((k : Matrix (Fin n) (Fin n) F) * X) = Φ X ∧
      Φ (X * (k : Matrix (Fin n) (Fin n) F)) = Φ X) :
    ∀ k ∈ K, ∀ Y, localMatrixFourier ψ Φ ((k : Matrix (Fin n) (Fin n) F) * Y) =
      localMatrixFourier ψ Φ Y ∧
      localMatrixFourier ψ Φ (Y * (k : Matrix (Fin n) (Fin n) F)) = localMatrixFourier ψ Φ Y := by
  intro k hk Y
  constructor
  · have h := localMatrixFourier_mul_mul ψ (one_mem _) (hK0 k hk) Φ ((k : Matrix _ _ F) * Y)
    have hfun : (fun X => Φ (((1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * X *
        (k : Matrix (Fin n) (Fin n) F))) = Φ := by
      funext X
      rw [Units.val_one, Matrix.one_mul, (hΦK k hk X).2]
    rw [hfun, inv_one, Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, Units.inv_mul,
      Matrix.one_mul] at h
    exact h
  · have h := localMatrixFourier_mul_mul ψ (hK0 k hk) (one_mem _) Φ (Y * (k : Matrix _ _ F))
    have hfun : (fun X => Φ ((k : Matrix (Fin n) (Fin n) F) * X *
        ((1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F))) = Φ := by
      funext X
      rw [Units.val_one, Matrix.mul_one, (hΦK k hk X).1]
    rw [hfun, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one] at h
    exact h
end GroundTheory.Automorphic.GodementJacquet

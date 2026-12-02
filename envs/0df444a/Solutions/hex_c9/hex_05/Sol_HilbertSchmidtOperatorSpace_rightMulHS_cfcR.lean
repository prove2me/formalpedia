-- Prove2me | solution 1 for HilbertSchmidtOperatorSpace.rightMulHS_cfcR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:52:21.626043+00:00
-- url     : https://prove2.me/submissions/60e0971b-8890-4f08-b74a-8c3d22d972e0

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_93.hex_53.Def_Quantum_TraceInequality_HilbertSchmidtOperatorSpace
import Theorems.hex_0f.hex_8d.Thm_HilbertSchmidtOperatorSpace_isSelfAdjoint_op
import Theorems.hex_6a.hex_23.Thm_HilbertSchmidtOperatorSpace_spectrum_op_eq
import Theorems.hex_18.hex_5d.Thm_HilbertSchmidtOperatorSpace_cfc_op_eq_op_cfc
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open HilbertSchmidtOperatorSpace
open LownerHeinzTheorem
universe u
noncomputable section
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ]
namespace HilbertSchmidtOperatorSpace
theorem _root_.solution
    (f : ℝ → ℝ) (A : QuantumState.B ℋ) (hA : IsSelfAdjoint A)
    (hf : ContinuousOn f (spectrum ℝ A)) :
    rightMulHS (cfcR f A) =
      cfcR f (rightMulHS A) := by
  rcases subsingleton_or_nontrivial (QuantumState.B ℋ) with h | h
  · haveI : Subsingleton (HSOp ℋ) := h
    ext x
    exact Subsingleton.elim _ _
  · letI : ContinuousFunctionalCalculus ℝ ((QuantumState.B ℋ)ᵐᵒᵖ) IsSelfAdjoint :=
      (IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
        (A := (QuantumState.B ℋ)ᵐᵒᵖ)).toContinuousFunctionalCalculus
    let φ : (ℋ →L[ℂ] ℋ)ᵐᵒᵖ →⋆ₐ[ℝ] (HSOp ℋ →L[ℂ] HSOp ℋ) := rightMulHSStarAlgHom (ℋ := ℋ)
    have hφ : Continuous φ := by
      exact LinearMap.continuous_of_finiteDimensional (rightMulHSLinearMap (ℋ := ℋ))
    have hopA : IsSelfAdjoint (MulOpposite.op A : (ℋ →L[ℂ] ℋ)ᵐᵒᵖ) := isSelfAdjoint_op
        (A := A) hA
    have hφA : IsSelfAdjoint (φ (MulOpposite.op A)) := hopA.map φ
    have hmap := StarAlgHom.map_cfc (φ := φ) (f := f) (a := MulOpposite.op A)
      (hf := by simpa [spectrum_op_eq (A := A) hA] using hf)
      (hφ := hφ) (ha := hopA) (hφa := hφA)
    have hopcfc :
        cfc (R := ℝ) (A := (ℋ →L[ℂ] ℋ)ᵐᵒᵖ) (p := IsSelfAdjoint) f (MulOpposite.op A) =
          MulOpposite.op (cfcR f A) :=
      cfc_op_eq_op_cfc (ℋ := ℋ) f A hA hf
    dsimp only [φ, rightMulHSStarAlgHom] at hmap
    simpa [cfcR, hopcfc] using hmap
end HilbertSchmidtOperatorSpace

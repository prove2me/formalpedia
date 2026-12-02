-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.traceOutLeft_tripartiteReference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:52:55.622383+00:00
-- url     : https://prove2.me/submissions/8cdcecaf-0df1-4090-8957-1f3471ca0285

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_0e.hex_58.Thm_QuantumChannel_CPTP_traceOutLeft_toFun
import Theorems.hex_0a.hex_ca.Thm_QuantumChannel_CPTP_traceOutThird_toFun
import Theorems.hex_1e.hex_fe.Thm_VonNeumann_traceOutLeft_map
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero
attribute [local simp] QuantumChannel.CPTP.traceOutLeft_toFun
attribute [local simp] QuantumChannel.CPTP.traceOutThird_toFun



set_option autoImplicit true
open QuantumState QuantumChannel VonNeumann TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder
open SandwichedRenyiRelativeEntropy
universe u
variable {A B C : Type u} [Qudit A] [Qudit B] [Qudit C]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution (X : L (A ⊗[ℂ] B)) (Y : L C) :
    traceOutLeft (tripartiteReference X Y) = TensorProduct.map (traceOutLeft X) Y := by
  obtain ⟨W, rfl⟩ := (endomorphismTensorEquiv (ℋ₁ := A) (ℋ₂ := B)).symm.surjective X
  induction W using TensorProduct.induction_on with
  | zero => simp [tripartiteReference]
  | tmul P Q =>
    rw [endomorphismTensorEquiv_symm_tmul]
    have hassoc : tripartiteReference (TensorProduct.map P Q) Y =
        TensorProduct.map P (TensorProduct.map Q Y) := by
      apply TensorProduct.ext'
      intro a bc
      induction bc using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => rfl
      | add b c hb hc =>
        simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hb hc
    rw [hassoc, traceOutLeft_map, traceOutLeft_map, TensorProduct.map_smul_left]
  | add U V hU hV =>
    simp only [map_add, TensorProduct.map_add_left, tripartiteReference] at hU hV ⊢
    rw [hU, hV]
end SandwichedRenyiRelativeEntropy

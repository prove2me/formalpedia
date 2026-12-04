-- Prove2me | solution 1 for GlobalTheory.TraceDiagonal.exists_rankOne_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:30.082962+00:00
-- url     : https://prove2.me/submissions/53794ece-1ed8-4177-9bbb-cf6cda4638c9

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Theorems.hex_5d.hex_8c.Thm_GlobalTheory_TraceDiagonal_exists_comp_of_isTraceClass
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_a0.hex_c1.Thm_GlobalTheory_OpTrace_trace_comp_comm
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ContinuousLinearMap Filter GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
open scoped InnerProductSpace Topology ComplexConjugate
open GlobalTheory GlobalTheory.TraceDiagonal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace GlobalTheory.TraceDiagonal
theorem _root_.solution {T : H →L[ℂ] H} (h : IsTraceClass T) :
    ∃ a b : stdIndex H → H, Summable (fun j => ‖b j‖ * ‖a j‖) ∧
      (∀ ψ φ, HasSum (fun j => ⟪ψ, a j⟫_ℂ * ⟪b j, φ⟫_ℂ) ⟪ψ, T φ⟫_ℂ) ∧
      HasSum (fun j => ⟪b j, a j⟫_ℂ) (trace T) := by
  obtain ⟨B, C, hB, hC, rfl⟩ := exists_comp_of_isTraceClass h
  set e := stdBasis H
  have hB2 : Summable fun j => ‖B (e j)‖ ^ 2 := (isHilbertSchmidt_iff e).1 hB
  have hC2 : Summable fun j => ‖adjoint C (e j)‖ ^ 2 := (isHilbertSchmidt_iff e).1 hC.adjoint
  refine ⟨fun j => B (e j), fun j => adjoint C (e j), ?_, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (hC2.add hB2)
    nlinarith [sq_nonneg (‖adjoint C (e j)‖ - ‖B (e j)‖), norm_nonneg (adjoint C (e j)),
      norm_nonneg (B (e j))]
  · intro ψ φ
    have h1 := e.hasSum_inner_mul_inner (adjoint B ψ) (C φ)
    have h2 : ⟪ψ, (B ∘L C) φ⟫_ℂ = ⟪adjoint B ψ, C φ⟫_ℂ := by rw [adjoint_inner_left]; rfl
    have h3 : (fun j => ⟪ψ, B (e j)⟫_ℂ * ⟪adjoint C (e j), φ⟫_ℂ) =
        fun i => ⟪adjoint B ψ, e i⟫_ℂ * ⟪e i, C φ⟫_ℂ := by
      funext j; rw [adjoint_inner_left, adjoint_inner_left]
    show HasSum (fun j => ⟪ψ, B (e j)⟫_ℂ * ⟪adjoint C (e j), φ⟫_ℂ) _
    rw [h3, h2]; exact h1
  · have h1 := hasSum_trace_comp e hC hB
    rw [← trace_comp_comm hB hC] at h1
    have h3 : (fun j => ⟪adjoint C (e j), B (e j)⟫_ℂ) = fun i => ⟪e i, (C ∘L B) (e i)⟫_ℂ := by
      funext j; rw [adjoint_inner_left]; rfl
    show HasSum (fun j => ⟪adjoint C (e j), B (e j)⟫_ℂ) _
    rw [h3]; exact h1
end GlobalTheory.TraceDiagonal

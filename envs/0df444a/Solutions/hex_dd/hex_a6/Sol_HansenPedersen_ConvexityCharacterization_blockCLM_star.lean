-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.blockCLM_star
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:18.818674+00:00
-- url     : https://prove2.me/submissions/9dbb7bc7-bc66-4159-ac02-35e30dde9e5f

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one

set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution (a b c d : L K) :
    star (blockCLM a b c d) = blockCLM (star a) (star c) (star b) (star d) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [blockCLM_apply, blockCLM_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  have h11 := ContinuousLinearMap.adjoint_inner_left a (y.fst) (x.fst)
  have h12 := ContinuousLinearMap.adjoint_inner_left c (y.fst) (x.snd)
  have h21 := ContinuousLinearMap.adjoint_inner_left b (y.snd) (x.fst)
  have h22 := ContinuousLinearMap.adjoint_inner_left d (y.snd) (x.snd)
  simp only [inner_add_left, inner_add_right] at *
  simpa [ContinuousLinearMap.star_eq_adjoint, add_assoc, add_left_comm, add_comm] using
    congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd h11 h12) (congrArg₂ HAdd.hAdd h21 h22)
end HansenPedersen.ConvexityCharacterization

-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.blockCLM_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:59:32.431207+00:00
-- url     : https://prove2.me/submissions/9ead5544-1b0f-4f6f-8819-0d33a1b26014

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero

set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
omit [CompleteSpace K]
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution :
    blockCLM (1 : L K) 0 0 (1 : L K) = (1 : L (WithLp 2 (K × K))) := by
  ext x
  apply WithLp.ofLp_injective
  ext
  · simp
  · simp
end HansenPedersen.ConvexityCharacterization

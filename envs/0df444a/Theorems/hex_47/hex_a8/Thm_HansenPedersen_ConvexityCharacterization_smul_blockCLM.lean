-- Prove2me | Theorems.hex_47.hex_a8.Thm_HansenPedersen_ConvexityCharacterization_smul_blockCLM
-- name    : HansenPedersen.ConvexityCharacterization.smul_blockCLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:57:42.490825+00:00
-- url     : https://prove2.me/theorems/47a8c4e1-93aa-5607-8ae8-695da982069e
-- title:
--   Convexity Characterization: smul block CLM
-- statement:
--   Real scalar multiplication of a block operator is entrywise scalar
--   multiplication.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L113-L121
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L113-L121

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem HansenPedersen.ConvexityCharacterization.smul_blockCLM (t : ℝ) (a b c d : L K) :
    t • blockCLM a b c d = blockCLM (t • a) (t • b) (t • c) (t • d) := by sorry

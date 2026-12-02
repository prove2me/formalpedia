-- Prove2me | Theorems.hex_18.hex_28.Thm_HansenPedersen_ConvexityCharacterization_diagMapCLM_fst_le_of_le
-- name    : HansenPedersen.ConvexityCharacterization.diagMapCLM_fst_le_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:57:59.064302+00:00
-- url     : https://prove2.me/theorems/18289f44-eb3c-5d8a-a1e4-7248cf12af14
-- title:
--   Convexity Characterization: diag Map CLM fst le of le
-- statement:
--   Order comparison of block diagonal operators implies the corresponding
--   order comparison of their first diagonal entries.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/SpectralBounds.lean#L44-L55
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/SpectralBounds.lean#L44-L55

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type u}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
omit [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]

theorem HansenPedersen.ConvexityCharacterization.diagMapCLM_fst_le_of_le {a b c d : L K}
    (ha : IsSelfAdjoint a) (hc : IsSelfAdjoint c)
    (h : HansenPedersen.Internal.diagMapCLM a b ≤ HansenPedersen.Internal.diagMapCLM c d) :
    a ≤ c := by sorry

-- Prove2me | Theorems.hex_03.hex_e4.Thm_HansenPedersen_ConvexityCharacterization_defectLeft_norm_le_one
-- name    : HansenPedersen.ConvexityCharacterization.defectLeft_norm_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:58:44.187856+00:00
-- url     : https://prove2.me/theorems/03e4bd61-a561-55d9-a7f1-91dd86aa55f2
-- title:
--   Convexity Characterization: defect Left norm le one
-- statement:
--   The left defect operator of a contraction is itself a contraction.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean#L223-L243
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean#L223-L243

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
set_option autoImplicit true
open HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
open scoped ComplexOrder

theorem HansenPedersen.ConvexityCharacterization.defectLeft_norm_le_one {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    {C : L K} (hC : ‖C‖ ≤ 1) :
    ‖defectLeft C‖ ≤ 1 := by sorry

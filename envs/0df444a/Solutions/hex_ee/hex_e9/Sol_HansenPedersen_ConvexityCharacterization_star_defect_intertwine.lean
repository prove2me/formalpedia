-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.star_defect_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:00.699466+00:00
-- url     : https://prove2.me/submissions/02396487-77b0-4cdd-a259-1cd544ff41af

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Theorems.hex_4c.hex_0f.Thm_HansenPedersen_ConvexityCharacterization_defectRight_selfAdjoint
import Theorems.hex_64.hex_57.Thm_HansenPedersen_ConvexityCharacterization_defectLeft_selfAdjoint
import Theorems.hex_c8.hex_f3.Thm_HansenPedersen_ConvexityCharacterization_defect_intertwine
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero


section
namespace HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
section NormalCFC517
namespace ConvexityCharacterization
open scoped ComplexOrder
section DefectOperators
@[fun_prop] private lemma sqrtOneSub_continuousOn_unit :
    ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 - t)) (Set.Icc (0 : ℝ) 1) := by
  simpa [sub_eq_add_neg] using (continuousOn_const.sub continuousOn_id).sqrt
end DefectOperators
end ConvexityCharacterization
end NormalCFC517
end HansenPedersen
end

set_option autoImplicit true
open HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
open scoped ComplexOrder
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    {C : L K} (hC : ‖C‖ ≤ 1) :
    star C * defectLeft C = defectRight C * star C := by
  have hDstar : star (defectRight C) = defectRight C :=
    (defectRight_selfAdjoint (K := K) C).star_eq
  have hEstar : star (defectLeft C) = defectLeft C :=
    (defectLeft_selfAdjoint (K := K) C).star_eq
  have h := defect_intertwine (K := K) hC
  have hstar := congrArg star h
  have hstar' : defectRight C * star C = star C * defectLeft C := by
    simpa [hDstar, hEstar, mul_assoc] using hstar
  simpa [eq_comm] using hstar'
end HansenPedersen.ConvexityCharacterization

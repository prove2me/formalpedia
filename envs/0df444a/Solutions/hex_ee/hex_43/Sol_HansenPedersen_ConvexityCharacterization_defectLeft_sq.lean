-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.defectLeft_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:20.237179+00:00
-- url     : https://prove2.me/submissions/785ca74f-e52d-4472-9c70-4471d3dc2fdb

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_d7.hex_d7.Thm_HansenPedersen_spectrum_subset_Icc_of_order_bounds_clm
import Theorems.hex_54.hex_75.Thm_LownerHeinzCore_OperatorAntitoneOn_mono
import Theorems.hex_9a.hex_97.Thm_LownerHeinzCore_OperatorConcaveOn_mono
import Theorems.hex_c1.hex_04.Thm_LownerHeinzCore_OperatorConvexOn_mono
import Theorems.hex_6f.hex_91.Thm_LownerHeinzCore_OperatorMonotoneOn_mono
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
private lemma spectrum_mul_star_self_subset_unit {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    {C : L K} (hC : ‖C‖ ≤ 1) :
    spectrum ℝ (C * star C) ⊆ Set.Icc (0 : ℝ) 1 := by
  have hC2 : ‖C * star C‖ ≤ 1 := by
    have hnorm : ‖C * star C‖ = ‖C‖ * ‖C‖ := by
      simpa [norm_star] using (CStarRing.norm_star_mul_self (x := star C))
    rw [hnorm]
    nlinarith [norm_nonneg C, hC]
  refine HansenPedersen.spectrum_subset_Icc_of_order_bounds_clm
    (K := K) (T := C * star C) (α := 0) (β := 1) (IsSelfAdjoint.mul_star_self C)
    (by simp [zero_smul]) ?_
  simpa [one_smul] using
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg C)).1 hC2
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
    defectLeft C * defectLeft C = (1 : L K) - C * star C := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t)
  have hg : ContinuousOn g (spectrum ℝ (C * star C)) := by
    exact sqrtOneSub_continuousOn_unit.mono (spectrum_mul_star_self_subset_unit hC)
  calc
    defectLeft C * defectLeft C = cfcR (ℋ := K) (fun t : ℝ ↦ g t * g t) (C * star C) := by
      dsimp [defectLeft, g, cfcR]
      rw [← cfc_mul _ _ _ hg hg]
    _ = cfcR (ℋ := K) (fun t : ℝ ↦ 1 - t) (C * star C) := by
      apply cfc_congr
      intro x hx
      have hx' := spectrum_mul_star_self_subset_unit (K := K) hC hx
      dsimp [g]
      have hnonneg : 0 ≤ 1 - x := by linarith [hx'.1, hx'.2]
      nlinarith [Real.sq_sqrt hnonneg]
    _ = (1 : L K) - C * star C := by
      dsimp [cfcR]
      change cfc (R := ℝ) (fun t : ℝ ↦ (1 : ℝ) - t) (C * star C) =
        (1 : L K) - C * star C
      rw [cfc_sub (R := ℝ) (A := L K) (p := IsSelfAdjoint)
        (f := fun _ : ℝ ↦ 1) (g := fun t : ℝ ↦ t)
        (a := C * star C) (hf := continuousOn_const) (hg := continuousOn_id),
        cfc_const_one (R := ℝ) (a := C * star C), cfc_id' (R := ℝ) (a := C * star C)]
end HansenPedersen.ConvexityCharacterization

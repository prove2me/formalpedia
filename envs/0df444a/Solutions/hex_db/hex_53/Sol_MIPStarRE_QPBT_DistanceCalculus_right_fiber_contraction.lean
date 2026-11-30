-- Prove2me | solution 1 for MIPStarRE.QPBT.DistanceCalculus.right_fiber_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T23:13:59.4285+00:00
-- url     : https://prove2.me/submissions/9b2da3e5-a039-4d16-b185-4b8f84775eee

-- Generated proof for MIPStarRE.QPBT.DistanceCalculus.right_fiber_contraction.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_d1.hex_86.Def_LIDT_MIPStarRE_LDT_Basic_TensorPlacement
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Theorems.hex_b7.hex_3d.Thm_LIDT_MIPStarRE_LDT_rightTensor_mono
import Theorems.hex_0a.hex_e7.Thm_MIPStarRE_QPBT_DistanceCalculus_measurement_fiber_sum_adjoint_mul_le_one

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.LDT.MakingMeasurementsProjective
end LIDT.MIPStarRE.LDT.MakingMeasurementsProjective
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT.DistanceCalculus
end MIPStarRE.QPBT.DistanceCalculus

/-!
# Tensor-placement and marginal identities

This module collects tensor-placement, marginal, and finite-fiber identities
used in data processing and the commutator estimate.

## References

- `references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:397-461`
- Blueprint `fact:triangle-for-simeq`, `fact:data-processing`, and
  `lem:commutation-analysis`
-/



open scoped BigOperators Matrix MatrixOrder ComplexOrder

open MIPStarRE.QPBT.DistanceCalculus

open LIDT.MIPStarRE.LDT LIDT.MIPStarRE.Quantum
open LIDT.MIPStarRE.LDT.MakingMeasurementsProjective

theorem solution {α β ιA ιB : Type*}
    [Fintype α] [Fintype β]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (M : _root_.LIDT.MIPStarRE.Quantum.Measurement (α × β) ιB) (a : α) :
    (1 - ∑ b : β, (_root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ιA) (M.effect (a, b)))ᴴ *
      _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ιA) (M.effect (a, b))).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  rw [sub_nonneg]
  calc
    ∑ b : β, (_root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ιA) (M.effect (a, b)))ᴴ *
          _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ιA) (M.effect (a, b)) =
        ∑ b : β, _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ιA)
          ((M.effect (a, b))ᴴ * M.effect (a, b)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [_root_.LIDT.MIPStarRE.LDT.rightTensor_conjTranspose, _root_.LIDT.MIPStarRE.LDT.rightTensor_mul_rightTensor]
    _ = _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ιA)
        (∑ b : β, (M.effect (a, b))ᴴ * M.effect (a, b)) :=
      _root_.LIDT.MIPStarRE.LDT.rightTensor_finset_sum Finset.univ _
    _ ≤ _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ιA) (1 : _root_.LIDT.MIPStarRE.Quantum.Op ιB) :=
      _root_.LIDT.MIPStarRE.LDT.rightTensor_mono (_root_.MIPStarRE.QPBT.DistanceCalculus.measurement_fiber_sum_adjoint_mul_le_one M a)
    _ = 1 := _root_.LIDT.MIPStarRE.LDT.rightTensor_one

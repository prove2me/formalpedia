-- Prove2me | solution 1 for GlobalTheory.WeylCell.U21HeisenbergElement.heisM_mul_opp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:09.185109+00:00
-- url     : https://prove2.me/submissions/8aa9401b-7fe1-4a79-ae3a-bc4f8b94e9e1

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
theorem solution {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b d c y x z : L)
    (h1 : 1 + b * x + c * z = 0) (h2 : b + c * y = 0) (h3 : x + d * z = 0) (s t : Fin n) :
    (heisM i j k b d c * heisM k j i y x z) s t = (if s = t then 1 else 0) - (if i = s ∧ i = t then 1 else 0) +
      (if i = s ∧ k = t then c else 0) + (if j = s ∧ j = t then d * y else 0) + (if j = s ∧ k = t then d else 0) +
      (if k = s ∧ i = t then z else 0) + (if k = s ∧ j = t then y else 0) := by
  simp only [heisM, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm, Matrix.single_mul_single_of_ne _ _ _ _ hjk,
    Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, Matrix.zero_apply]
  have f1 : (if i = s ∧ i = t then b * x else 0) + (if i = s ∧ i = t then c * z else 0) =
      -(if i = s ∧ i = t then 1 else 0) := by
    split_ifs
    · linear_combination h1
    · ring
  have f2 : (if i = s ∧ j = t then b else 0) + (if i = s ∧ j = t then c * y else 0) = 0 := by
    split_ifs
    · exact h2
    · ring
  have f3 : (if j = s ∧ i = t then x else 0) + (if j = s ∧ i = t then d * z else 0) = 0 := by
    split_ifs
    · exact h3
    · ring
  linear_combination f1 + f2 + f3

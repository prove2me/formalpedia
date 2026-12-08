-- Prove2me | solution 3 for PI.DatumBlockEigen.Unit.map_liftO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:06.960479+00:00
-- url     : https://prove2.me/submissions/82fd7295-1dc1-46ba-acff-c6f32a81864f

import Mathlib
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_f1.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BlockEigenvalues_IsIntInvOfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.DatumBlockEigen PI.DatumBlockEigen.Unit
variable {F : Type} [Field F] (O : Subring F) (ϖ : F)
theorem solution {m n : Type} (N : Matrix m n F) (h : ∀ i j, N i j ∈ O) :
    (liftO O N h).map O.subtype = N := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold liftO; try unfold map; try unfold O.subtype; first | rfl | ring | abel | norm_num | simp_all | grind)

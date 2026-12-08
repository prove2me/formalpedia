-- Prove2me | solution 3 for GlobalTheory.RealIwasawa.uMat_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:29:16.642016+00:00
-- url     : https://prove2.me/submissions/2c8af158-6696-4488-a469-9dd1a498d971

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}
variable {ε : Fin n → Bool}
theorem solution (g h : Formalism.REAL.UJ ε) : uMat (g * h) = uMat g * uMat h := by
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
  | (try unfold uMat; first | rfl | ring | abel | norm_num | simp_all | grind)

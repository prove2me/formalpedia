-- Prove2me | solution 1 for GlobalTheory.HeckeCosetLevel.toGQ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:46.337968+00:00
-- url     : https://prove2.me/submissions/6c501a44-fcbc-4137-8375-2b0273e06aaf

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ef.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeProductInvariant
import Theorems.hex_b2.hex_75.Thm_GlobalTheory_HeckeCosetLevel_toGQ_val
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.HeckeCosetLevel
namespace GlobalTheory.HeckeCosetLevel
theorem _root_.solution (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) (hB : 0 < B.det) :
    toGQ (A * B) = toGQ A * toGQ B := by
  have hAB : 0 < (A * B).det := by rw [Matrix.det_mul]; exact mul_pos hA hB
  apply Subtype.ext; apply Units.ext
  rw [toGQ_val _ hAB]
  simp only [Subgroup.coe_mul, Units.val_mul]
  rw [toGQ_val _ hA, toGQ_val _ hB, Matrix.map_mul]
end GlobalTheory.HeckeCosetLevel

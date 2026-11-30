-- Prove2me | solution 1 for GlobalTheory.HeckeCosetLevel.reps_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:42:15.20953+00:00
-- url     : https://prove2.me/submissions/aced4347-c01e-4d17-b18e-16c532e47c79

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ef.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeProductInvariant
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
theorem _root_.solution (M q : ℕ) (σ : SL(2, ℤ)) (i : Fin (q + 1)) : (reps M q σ i).det = q := by
  unfold reps; split_ifs <;> simp [Matrix.det_fin_two]
end GlobalTheory.HeckeCosetLevel

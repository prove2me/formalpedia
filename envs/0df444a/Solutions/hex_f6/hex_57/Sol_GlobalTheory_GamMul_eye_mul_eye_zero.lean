-- Prove2me | solution 1 for GlobalTheory.GamMul.eye_mul_eye_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:07:34.487695+00:00
-- url     : https://prove2.me/submissions/52cae3fe-dc58-4c9f-9b22-04986d15a1df

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_f9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixValuesUnipotentDiagonal
import Theorems.hex_82.hex_2e.Thm_GlobalTheory_GamMul_put_mul_put


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul
namespace GlobalTheory.GamMul
theorem _root_.solution {R : Type} [CommRing R] (n o₁ o₂ o₃ o₄ b c : ℕ) (h : o₂ + b ≤ o₃ ∨ o₃ + c ≤ o₂) :
    eye R n o₁ o₂ b * eye R n o₃ o₄ c = 0 := by
  unfold eye
  exact (put_mul_put R n o₁ o₂ o₃ o₄ b b c c (1 : Matrix (Fin b) (Fin b) R) 0 1).2 h
end GlobalTheory.GamMul

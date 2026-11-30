-- Prove2me | solution 1 for GlobalTheory.GamMul.toGL_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:07:36.66099+00:00
-- url     : https://prove2.me/submissions/5f431761-8cf1-42d4-9b65-62553a62887a

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_f9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixValuesUnipotentDiagonal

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
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (M N : Matrix (Fin n) (Fin n) R) (h₁ : M * N = 1)
    (h₂ : N * M = 1) : toGL M = ⟨M, N, h₁, h₂⟩ := by
  unfold toGL
  have hu : IsUnit M := ⟨⟨M, N, h₁, h₂⟩, rfl⟩
  rw [dif_pos hu]
  exact Units.ext rfl
end GlobalTheory.GamMul

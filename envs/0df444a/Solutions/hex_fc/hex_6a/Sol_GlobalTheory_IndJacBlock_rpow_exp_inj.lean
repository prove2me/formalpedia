-- Prove2me | solution 1 for GlobalTheory.IndJacBlock.rpow_exp_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:15:09.98263+00:00
-- url     : https://prove2.me/submissions/7e928dc8-e430-49ec-b0d7-1346a7278ee6

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockCharactersDistinct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.IndJacBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndJacBlock
theorem _root_.solution {b x y : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (h : b ^ x = b ^ y) : x = y := by
  have hl : Real.log b ≠ 0 := (Real.log_neg hb0 hb1).ne
  have := congrArg Real.log h
  rw [Real.log_rpow hb0, Real.log_rpow hb0] at this
  exact mul_right_cancel₀ hl this
end GlobalTheory.IndJacBlock

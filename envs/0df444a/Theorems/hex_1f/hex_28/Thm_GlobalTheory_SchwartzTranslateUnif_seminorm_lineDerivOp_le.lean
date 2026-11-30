-- Prove2me | Theorems.hex_1f.hex_28.Thm_GlobalTheory_SchwartzTranslateUnif_seminorm_lineDerivOp_le
-- name    : GlobalTheory.SchwartzTranslateUnif.seminorm_lineDerivOp_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T19:48:06.530089+00:00
-- url     : https://prove2.me/theorems/1f281def-ecfc-4ee1-9678-d9e611489bd3
-- title:
--   Schwartz Translate Unif: seminorm line Deriv Op le
-- statement:
--   The Schwartz Translate Unif construction uses the seminorm line Deriv Op le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTranslateTaylorSecondOrder.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTranslateTaylorSecondOrder.lean#L12-L30

import Mathlib
import Definitions.hex_70.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTemperateGrowthProdMkConst
import Definitions.hex_6f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormTranslateSubLineDerivLe
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslateTaylorSecondOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
open GlobalTheory.SchwartzFstOp
open GlobalTheory GlobalTheory.SchwartzTranslateUnif
open GlobalTheory.SchwartzTranslate

theorem GlobalTheory.SchwartzTranslateUnif.seminorm_lineDerivOp_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V)
    (g : 𝓢(V, ℂ)) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (LineDeriv.lineDerivOpCLM ℂ 𝓢(V, ℂ) a g)
      ≤ ‖a‖ * SchwartzMap.seminorm ℂ k (n + 1) g := by sorry

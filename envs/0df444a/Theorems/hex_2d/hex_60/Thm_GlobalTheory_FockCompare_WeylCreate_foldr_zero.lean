-- Prove2me | Theorems.hex_2d.hex_60.Thm_GlobalTheory_FockCompare_WeylCreate_foldr_zero
-- name    : GlobalTheory.FockCompare.WeylCreate.foldr_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:59.582132+00:00
-- url     : https://prove2.me/theorems/2d60a362-6a99-54d2-a834-9d4f8262afa9
-- title:
--   Weyl Create: foldr zero
-- statement:
--   The Weyl Create construction uses the foldr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsKilledByOperatorProductsSuccCreationApply.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsKilledByOperatorProductsSuccCreationApply.lean#L29-L32

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_d9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKilledByOperatorProductsSuccCreationApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.WeylCreate
open GlobalTheory.FockCompare
variable {I M : Type} [AddCommGroup M] [Module ℂ M] {a : I → Module.End ℂ M}

theorem GlobalTheory.FockCompare.WeylCreate.foldr_zero (l : List I) : l.foldr (fun i x => a i x) (0 : M) = 0 := by sorry

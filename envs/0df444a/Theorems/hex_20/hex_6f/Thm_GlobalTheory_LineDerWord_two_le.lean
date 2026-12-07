-- Prove2me | Theorems.hex_20.hex_6f.Thm_GlobalTheory_LineDerWord_two_le
-- name    : GlobalTheory.LineDerWord.two_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:56:36.101478+00:00
-- url     : https://prove2.me/theorems/206f6b43-c85a-45d6-8843-6903a6fb65fb
-- title:
--   Line Der Word: two le
-- statement:
--   The Line Der Word construction uses the two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L13-L14

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_44.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LineDerWord

theorem GlobalTheory.LineDerWord.two_le : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by sorry

-- Prove2me | Theorems.hex_12.hex_9e.Thm_GlobalTheory_LineDerWord_smooth_nd
-- name    : GlobalTheory.LineDerWord.smooth_nd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:29.34762+00:00
-- url     : https://prove2.me/theorems/129e8586-6165-509d-9d0d-74da55a9eaa3
-- title:
--   Line Der Word: smooth nd
-- statement:
--   The Line Der Word construction uses the smooth nd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L30-L47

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

theorem GlobalTheory.LineDerWord.smooth_nd : ∀ (k : ℕ) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : (Fin k → ℝ) → Y → ℂ), ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × Y => H p.1 p.2) →
    ContDiff ℝ ∞ (fun y => nd k (fun s => H s y))
  := by sorry

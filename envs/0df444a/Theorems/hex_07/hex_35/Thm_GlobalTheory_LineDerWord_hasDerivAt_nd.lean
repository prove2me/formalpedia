-- Prove2me | Theorems.hex_07.hex_35.Thm_GlobalTheory_LineDerWord_hasDerivAt_nd
-- name    : GlobalTheory.LineDerWord.hasDerivAt_nd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:44:08.414759+00:00
-- url     : https://prove2.me/theorems/0735eeff-6096-54f9-8e6a-62837771e79c
-- title:
--   Line Der Word: has Deriv At nd
-- statement:
--   The Line Der Word construction uses the has Deriv At nd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L80-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L80-L104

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

theorem GlobalTheory.LineDerWord.hasDerivAt_nd : ∀ (k : ℕ) (H : (Fin k → ℝ) → ℝ → ℂ),
    ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × ℝ => H p.1 p.2) → ∀ t₀ : ℝ,
    HasDerivAt (fun t => nd k (fun s => H s t)) (nd k (fun s => deriv (H s) t₀)) t₀
  := by sorry

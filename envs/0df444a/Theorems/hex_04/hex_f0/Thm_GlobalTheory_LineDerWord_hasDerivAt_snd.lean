-- Prove2me | Theorems.hex_04.hex_f0.Thm_GlobalTheory_LineDerWord_hasDerivAt_snd
-- name    : GlobalTheory.LineDerWord.hasDerivAt_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:43.963369+00:00
-- url     : https://prove2.me/theorems/04f0d80d-9b18-5fae-8383-5684c6a2dfea
-- title:
--   Line Der Word: has Deriv At snd
-- statement:
--   The Line Der Word construction uses the has Deriv At snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L53-L57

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

theorem GlobalTheory.LineDerWord.hasDerivAt_snd (G : ℝ × ℝ → ℂ) (hG : ContDiff ℝ ∞ G) (s t : ℝ) :
    HasDerivAt (fun t' : ℝ => G (s, t')) (fderiv ℝ G (s, t) (0, 1)) t := by sorry

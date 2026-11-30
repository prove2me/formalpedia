-- Prove2me | Theorems.hex_30.hex_36.Thm_GlobalTheory_ThetaMetSmooth_im_smooth
-- name    : GlobalTheory.ThetaMetSmooth.im_smooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:10:51.705357+00:00
-- url     : https://prove2.me/theorems/3036c88e-fc8f-5680-8ae2-831c2f3a2186
-- title:
--   Theta Met Smooth: im smooth
-- statement:
--   The Theta Met Smooth construction uses the im smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodQuadraticFormsSmooth.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodQuadraticFormsSmooth.lean#L54-L56

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetSmooth
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem GlobalTheory.ThetaMetSmooth.im_smooth {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) (i j : Fin g) :
    ContDiffOn ℝ ∞ (fun P : Pt E g => (τ P.1).map Complex.im i j) (cov B g) := by sorry

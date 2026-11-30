-- Prove2me | Theorems.hex_48.hex_69.Thm_GlobalTheory_FrameIndep_cj_sgnMat
-- name    : GlobalTheory.FrameIndep.cj_sgnMat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:23:55.207246+00:00
-- url     : https://prove2.me/theorems/4869b152-eefc-5551-a270-305b046d9d60
-- title:
--   Frame Indep: cj sgn Mat
-- statement:
--   The Frame Indep construction uses the cj sgn Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L88-L89

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate

theorem GlobalTheory.FrameIndep.cj_sgnMat (r p : ℕ) : cj (sgnMat r p) = sgnMat r p := by sorry

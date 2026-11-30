-- Prove2me | Theorems.hex_13.hex_1d.Thm_GlobalTheory_FrameIndep_cjW_cjW
-- name    : GlobalTheory.FrameIndep.cjW_cjW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:24.115679+00:00
-- url     : https://prove2.me/theorems/131d8d86-3b1b-4c03-be0d-c3ddbed2083f
-- title:
--   Frame Indep: cj W cj W
-- statement:
--   The Frame Indep construction uses the cj W cj W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L130-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L130-L137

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

theorem GlobalTheory.FrameIndep.cjW_cjW {ι : Type} [Fintype ι] {r : ℕ} {k l : ι → Matrix (Fin r) (Fin r) ℂ} (h : ∀ t, l t * k t = 1)
    (Y : WW ι r) : cjW l k (cjW k l Y) = Y := by sorry

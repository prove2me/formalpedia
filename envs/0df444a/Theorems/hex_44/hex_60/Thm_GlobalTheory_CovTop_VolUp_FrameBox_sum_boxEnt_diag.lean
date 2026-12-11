-- Prove2me | Theorems.hex_44.hex_60.Thm_GlobalTheory_CovTop_VolUp_FrameBox_sum_boxEnt_diag
-- name    : GlobalTheory.CovTop.VolUp.FrameBox.sum_boxEnt_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T06:16:59.127144+00:00
-- url     : https://prove2.me/theorems/44603edb-a442-560a-b845-f15d25f90758
-- title:
--   Frame Box: sum box Ent diag
-- statement:
--   The Frame Box construction uses the sum box Ent diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianBasisVectorTraceFreeSkewCond.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianBasisVectorTraceFreeSkewCond.lean#L7-L27

import Mathlib
import Definitions.hex_b4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsIdent
import Definitions.hex_ee.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianBasisVectorTraceFreeSkewCond
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.FrameBox
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.FrameBox

theorem GlobalTheory.CovTop.VolUp.FrameBox.sum_boxEnt_diag {r : ℕ} (d : Fin r → ℝ) (z a b : Fin r) (h : (a, b) ≠ (z, z)) :
    ∑ c, boxEnt d z a b c c = 0 := by sorry

-- Prove2me | Theorems.hex_0e.hex_b6.Thm_GlobalTheory_FlagFrame_isUnit_subGram_stepGram
-- name    : GlobalTheory.FlagFrame.isUnit_subGram_stepGram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:12.682898+00:00
-- url     : https://prove2.me/theorems/0eb66f31-079a-5c2d-bf6d-ed2e3520a256
-- title:
--   Flag Frame: is Unit sub Gram step Gram
-- statement:
--   The Flag Frame construction uses the is Unit sub Gram step Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L38-L40

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {n : ℕ}

theorem GlobalTheory.FlagFrame.isUnit_subGram_stepGram {K : Matrix (Fin n) (Fin n) ℂ} (h : K.PosDef) (i : Fin n) :
    IsUnit (subGram (stepGram K i)).det := by sorry

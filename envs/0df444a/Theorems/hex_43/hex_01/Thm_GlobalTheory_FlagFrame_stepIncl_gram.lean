-- Prove2me | Theorems.hex_43.hex_01.Thm_GlobalTheory_FlagFrame_stepIncl_gram
-- name    : GlobalTheory.FlagFrame.stepIncl_gram
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:00:26.684973+00:00
-- url     : https://prove2.me/theorems/43013c3e-7478-58b3-b022-db4c9c2e7ad3
-- title:
--   Flag Frame: step Incl gram
-- statement:
--   The Flag Frame construction uses the step Incl gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L25-L29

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

theorem GlobalTheory.FlagFrame.stepIncl_gram (i : Fin n) (K : Matrix (Fin n) (Fin n) ℂ) :
    (stepIncl i)ᵀ * K * (stepIncl i)ᴴᵀ = stepGram K i := by sorry

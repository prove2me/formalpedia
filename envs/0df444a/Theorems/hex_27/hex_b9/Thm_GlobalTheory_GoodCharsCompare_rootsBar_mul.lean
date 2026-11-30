-- Prove2me | Theorems.hex_27.hex_b9.Thm_GlobalTheory_GoodCharsCompare_rootsBar_mul
-- name    : GlobalTheory.GoodCharsCompare.rootsBar_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:32.524483+00:00
-- url     : https://prove2.me/theorems/27b9d785-32ce-5ccf-9d70-01ded7e79f8a
-- title:
--   Good Chars Compare: roots Bar mul
-- statement:
--   The Good Chars Compare construction uses the roots Bar mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L32-L35

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GoodCharsCompare.rootsBar_mul {f h : (ZMod g)[X]} (hf : f ≠ 0) (hh : h ≠ 0) :
    rootsBar (f * h) = rootsBar f + rootsBar h := by sorry

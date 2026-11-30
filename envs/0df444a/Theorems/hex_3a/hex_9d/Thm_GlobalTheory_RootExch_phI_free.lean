-- Prove2me | Theorems.hex_3a.hex_9d.Thm_GlobalTheory_RootExch_phI_free
-- name    : GlobalTheory.RootExch.phI_free
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:15:35.40769+00:00
-- url     : https://prove2.me/theorems/3a9dd658-9af5-44b0-be95-702f937d3b3f
-- title:
--   Root Exch: ph I free
-- statement:
--   The Root Exch construction uses the ph I free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L284-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L284-L286

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
variable {k s i : ℕ}

theorem GlobalTheory.RootExch.phI_free (hs : i ≤ s) (a b c : Fin N) (h : phI k s i a b) (h' : phI k s i b c) : ¬ eeI k s a c := by sorry

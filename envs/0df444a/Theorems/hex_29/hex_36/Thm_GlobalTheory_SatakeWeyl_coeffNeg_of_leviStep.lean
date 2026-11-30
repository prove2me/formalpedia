-- Prove2me | Theorems.hex_29.hex_36.Thm_GlobalTheory_SatakeWeyl_coeffNeg_of_leviStep
-- name    : GlobalTheory.SatakeWeyl.coeffNeg_of_leviStep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T19:47:44.997229+00:00
-- url     : https://prove2.me/theorems/29365681-3fd9-4915-88f7-8bfd2747bde0
-- title:
--   Satake Weyl: coeff Neg of levi Step
-- statement:
--   The Satake Weyl construction uses the coeff Neg of levi Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitarySatakeCoeffLastSignChangeOfLeviReduction.lean#L154-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitarySatakeCoeffLastSignChangeOfLeviReduction.lean#L154-L173

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySatakeCoeffLastSignChangeOfLeviReduction
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.SatakeWeyl

theorem GlobalTheory.SatakeWeyl.coeffNeg_of_leviStep : LeviStep → IndexTwo → IndexThree → CoeffNeg := by sorry

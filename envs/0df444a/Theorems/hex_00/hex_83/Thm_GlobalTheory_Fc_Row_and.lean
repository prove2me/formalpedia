-- Prove2me | Theorems.hex_00.hex_83.Thm_GlobalTheory_Fc_Row_and
-- name    : GlobalTheory.Fc.Row.and
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:24:49.391576+00:00
-- url     : https://prove2.me/theorems/0083e78b-c91f-5f66-b4c6-ea48df6dea24
-- title:
--   Row: and
-- statement:
--   The Row construction uses the and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L313-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L313-L317

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
variable {Q Lk}

theorem GlobalTheory.Fc.Row.and {H H' : ∀ 𝒜 : FamClass, RawSel Bd 𝒜 → Prop} (h : Row Q Lk H) (h' : Row Q Lk H') :
    Row Q Lk fun 𝒜 σ => H 𝒜 σ ∧ H' 𝒜 σ := by sorry

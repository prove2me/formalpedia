-- Prove2me | Theorems.hex_38.hex_72.Thm_GlobalTheory_Fc_familyClassWithFurtherProperties_mono
-- name    : GlobalTheory.Fc.familyClassWithFurtherProperties_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:28:01.394401+00:00
-- url     : https://prove2.me/theorems/3872f481-78be-56d5-b640-5085ecb7666a
-- title:
--   Fc: family Class With Further Properties mono
-- statement:
--   The Fc construction uses the family Class With Further Properties mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L240-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L240-L243

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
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

theorem GlobalTheory.Fc.familyClassWithFurtherProperties_mono {QO QO' : ∀ D : D7, Obj D → Prop} (h : ∀ D O, QO D O → QO' D O) {eps : ℝ} (Fm : FamP eps)
    (hc : DQ.cls7 QO Fm) : DQ.cls7 QO' Fm := by sorry

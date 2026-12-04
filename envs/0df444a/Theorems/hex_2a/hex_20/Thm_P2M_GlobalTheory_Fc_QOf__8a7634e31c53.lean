-- Prove2me | Theorems.hex_2a.hex_20.Thm_P2M_GlobalTheory_Fc_QOf__8a7634e31c53
-- name    : P2M_GlobalTheory_Fc_QOf__8a7634e31c53
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:28:00.407021+00:00
-- url     : https://prove2.me/theorems/2a2070bc-5620-5aa7-b786-4870e8a2cc75
-- title:
--   P2 M Global Theory Fc QOf  8a7634e31c53: P2 M Global Theory Fc QOf  8a7634e31c53
-- statement:
--   The P2 M Global Theory Fc QOf  8a7634e31c53 construction uses the P2 M Global Theory Fc QOf  8a7634e31c53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L360-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L360-L362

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
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
variable {Q Lk}

theorem P2M_GlobalTheory_Fc_QOf__8a7634e31c53 {E : Par → BdP Bd} (hx : ExB Q Lk) (he : RowE Q Lk E) :
    EvP fun κ K => ∀ β : BPt K, β.Is Q → QOf Q Lk E κ β.D β.O := by sorry

alias «GlobalTheory».«Fc».«QOf₂» := P2M_GlobalTheory_Fc_QOf__8a7634e31c53

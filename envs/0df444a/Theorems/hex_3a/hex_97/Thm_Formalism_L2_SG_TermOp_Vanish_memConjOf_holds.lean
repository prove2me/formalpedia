-- Prove2me | Theorems.hex_3a.hex_97.Thm_Formalism_L2_SG_TermOp_Vanish_memConjOf_holds
-- name    : Formalism.L2.SG.TermOp.Vanish.memConjOf_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:04:55.846191+00:00
-- url     : https://prove2.me/theorems/3a972632-c709-5c0d-ae08-76180562c98e
-- title:
--   Vanish: mem Conj Of holds
-- statement:
--   The Vanish construction uses the mem Conj Of holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfMemConj.lean#L56-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfMemConj.lean#L56-L129

import Mathlib
import Definitions.hex_cc.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMemSteps
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_1e.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMemConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.TermOp.Vanish.memConjOf_holds : MemConjOf := by sorry

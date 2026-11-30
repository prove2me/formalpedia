-- Prove2me | Theorems.hex_16.hex_7e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restGcA
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.restGcA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:26:02.793451+00:00
-- url     : https://prove2.me/theorems/167e0f3d-46e1-5a3f-bbe6-d5be79727b76
-- title:
--   Pf: rest Gc A
-- statement:
--   The Pf construction uses the rest Gc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CommonEigenvectorThird.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CommonEigenvectorThird.lean#L26-L27

import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
import Definitions.hex_89.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SxMuAltInt
import Definitions.hex_d6.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CommonEigenvectorThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.restGcA (X : Sys p) : RestGcA X := by sorry

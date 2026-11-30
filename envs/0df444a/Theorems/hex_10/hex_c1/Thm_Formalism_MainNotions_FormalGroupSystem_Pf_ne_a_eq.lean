-- Prove2me | Theorems.hex_10.hex_c1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_a_eq
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ne_a_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:55:55.737992+00:00
-- url     : https://prove2.me/theorems/10c141df-1f89-5bfe-b5dd-2203ffa465a0
-- title:
--   Pf: ne a eq
-- statement:
--   The Pf construction uses the ne a eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NeSumLe.lean#L116-L119

import Definitions.hex_e6.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundLargePrimes
import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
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
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ne_a_eq : L.sc.a = L.sc.X' * L.sc.b' := by sorry

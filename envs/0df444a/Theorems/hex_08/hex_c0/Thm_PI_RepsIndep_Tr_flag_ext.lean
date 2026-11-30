-- Prove2me | Theorems.hex_08.hex_c0.Thm_PI_RepsIndep_Tr_flag_ext
-- name    : PI.RepsIndep.Tr.flag_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:19:42.298875+00:00
-- url     : https://prove2.me/theorems/08c02b05-3bf9-5bfd-9c14-412afb623376
-- title:
--   Tr: flag ext
-- statement:
--   The Tr construction uses the flag ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L118-L123

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ}

theorem PI.RepsIndep.Tr.flag_ext {T : E} {F G : FlagG S r T} (he : F.e = G.e) (hz : F.z = G.z) : F = G := by sorry

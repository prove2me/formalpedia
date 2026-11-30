-- Prove2me | Theorems.hex_1c.hex_dc.Thm_SumOrbCW_iotaH_bijective
-- name    : SumOrbCW.iotaH_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:39:35.2766+00:00
-- url     : https://prove2.me/theorems/1cdcde84-9d8c-5221-83ac-9cc58cfda168
-- title:
--   Sum Orb CW: iota H bijective
-- statement:
--   The Sum Orb CW construction uses the iota H bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitSumCount/TauPlBijective.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitSumCount/TauPlBijective.lean#L12-L25

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3d.hex_2f.Def_Formalism_TameInertiaTowers_CentralOrderTwo_OrderOfThreeUnitsTwoPow
import Definitions.hex_a1.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_TauPlBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open SumOrbCW

theorem SumOrbCW.iotaH_bijective (e : ℕ) : Function.Bijective (iotaH e) := by sorry

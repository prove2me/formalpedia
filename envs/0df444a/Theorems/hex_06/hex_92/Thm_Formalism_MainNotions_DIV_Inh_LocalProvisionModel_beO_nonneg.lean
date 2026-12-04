-- Prove2me | Theorems.hex_06.hex_92.Thm_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_beO_nonneg
-- name    : Formalism.MainNotions.DIV.Inh.LocalProvisionModel.beO_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:12.861424+00:00
-- url     : https://prove2.me/theorems/06923bb0-d23a-59cd-9e1d-ffc89c001622
-- title:
--   Local Provision Model: be O nonneg
-- statement:
--   The Local Provision Model construction uses the be O nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/SubsingletonRankIndicatorIff.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/SubsingletonRankIndicatorIff.lean#L106-L108

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts NumberField
open Formalism.MainNotions.DIV.Inh.LocalProvisionModel
variable (D : D7)

theorem Formalism.MainNotions.DIV.Inh.LocalProvisionModel.beO_nonneg (a : 𝓞 D.host.E) : 0 ≤ beO D a a := by sorry

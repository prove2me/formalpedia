-- Prove2me | Theorems.hex_29.hex_63.Thm_DiscreteGroups_sglob_LConv_extremeIrred
-- name    : DiscreteGroups.sglob.LConv.extremeIrred
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:57:25.755358+00:00
-- url     : https://prove2.me/theorems/29631c25-fe15-5f93-a33f-2efc8792aa2a
-- title:
--   LConv: extreme Irred
-- statement:
--   The LConv construction uses the extreme Irred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrr.lean#L53-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrr.lean#L53-L84

import Definitions.hex_85.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrAvg
import Definitions.hex_0c.hex_05.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open UniformSpace GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
open IrreduciblePresentation

theorem DiscreteGroups.sglob.LConv.extremeIrred : ExtremeIrred := by sorry

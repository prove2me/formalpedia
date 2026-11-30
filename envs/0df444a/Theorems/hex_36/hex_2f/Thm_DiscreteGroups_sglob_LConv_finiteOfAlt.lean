-- Prove2me | Theorems.hex_36.hex_2f.Thm_DiscreteGroups_sglob_LConv_finiteOfAlt
-- name    : DiscreteGroups.sglob.LConv.finiteOfAlt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:17:39.350438+00:00
-- url     : https://prove2.me/theorems/362fdaab-0b18-5905-9ad1-c07591d0a3e2
-- title:
--   LConv: finite Of Alt
-- statement:
--   The LConv construction uses the finite Of Alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvDens.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvDens.lean#L50-L64

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_34.hex_5c.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
open CompanionTheory.D.gk.admitted

theorem DiscreteGroups.sglob.LConv.finiteOfAlt : FiniteOfAlt := by sorry

-- Prove2me | Theorems.hex_1d.hex_a9.Thm_DiscreteGroups_sglob_LConv_sepOfExtreme
-- name    : DiscreteGroups.sglob.LConv.sepOfExtreme
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:10:20.094162+00:00
-- url     : https://prove2.me/theorems/1da91c38-c22d-50a0-892a-f7968f1c1d33
-- title:
--   LConv: sep Of Extreme
-- statement:
--   The LConv construction uses the sep Of Extreme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSep.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSep.lean#L11-L39

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_74.hex_5e.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepT
import Definitions.hex_c0.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv

theorem DiscreteGroups.sglob.LConv.sepOfExtreme : SepOfExtreme := by sorry

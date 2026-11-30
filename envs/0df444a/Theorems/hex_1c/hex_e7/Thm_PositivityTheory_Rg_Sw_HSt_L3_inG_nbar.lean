-- Prove2me | Theorems.hex_1c.hex_e7.Thm_PositivityTheory_Rg_Sw_HSt_L3_inG_nbar
-- name    : PositivityTheory.Rg.Sw.HSt.L3.inG_nbar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:18:14.84756+00:00
-- url     : https://prove2.me/theorems/1ce75e5c-1c81-554c-8540-351a0189ad37
-- title:
--   L3: in G nbar
-- statement:
--   The L3 construction uses the in G nbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/DetFirstCayleyBlockNeGroup.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/DetFirstCayleyBlockNeGroup.lean#L16-L17

import Definitions.hex_13.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_VanishInv
import Definitions.hex_c8.hex_1e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TCMatB
import Definitions.hex_5e.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DetFirstCayleyBlockNeGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.L3
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.L3.inG_nbar (t : ℝ) : InG (nbar (n := n) t) := by sorry

-- Prove2me | Theorems.hex_1e.hex_72.Thm_PositivityTheory_Rg_Sw_Glob_DecH_inG_dual
-- name    : PositivityTheory.Rg.Sw.Glob.DecH.inG_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:08:47.236177+00:00
-- url     : https://prove2.me/theorems/1e720b86-8907-5a1e-8742-de6d871d5b67
-- title:
--   Dec H: in G dual
-- statement:
--   The Dec H construction uses the in G dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DecompA.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DecompA.lean#L20-L31

import Definitions.hex_70.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocOpSt
import Definitions.hex_a1.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DecompA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DecH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DecH.inG_dual {g : M2 n} (h : InG g) : g * JJ n * gᴴ = JJ n := by sorry

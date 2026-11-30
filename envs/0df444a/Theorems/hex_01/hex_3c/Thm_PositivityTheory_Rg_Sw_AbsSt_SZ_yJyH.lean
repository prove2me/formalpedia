-- Prove2me | Theorems.hex_01.hex_3c.Thm_PositivityTheory_Rg_Sw_AbsSt_SZ_yJyH
-- name    : PositivityTheory.Rg.Sw.AbsSt.SZ.yJyH
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:14:16.290836+00:00
-- url     : https://prove2.me/theorems/013c56d9-820f-540c-8c5a-657d792daa78
-- title:
--   SZ: y Jy H
-- statement:
--   The SZ construction uses the y Jy H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecZeroA.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecZeroA.lean#L44-L54

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_24.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecZeroA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Set
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.SZ
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.SZ.yJyH {M : M2 n} (h : InG M) : M * JJ n * Mᴴ = JJ n := by sorry

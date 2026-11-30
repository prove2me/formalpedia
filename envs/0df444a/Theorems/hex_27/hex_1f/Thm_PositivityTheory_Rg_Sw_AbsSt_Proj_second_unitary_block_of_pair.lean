-- Prove2me | Theorems.hex_27.hex_1f.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_second_unitary_block_of_pair
-- name    : PositivityTheory.Rg.Sw.AbsSt.Proj.second_unitary_block_of_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:10:08.218977+00:00
-- url     : https://prove2.me/theorems/271f77a7-bf41-5d9f-918c-2fe4764514ab
-- title:
--   Proj: second unitary block of pair
-- statement:
--   The Proj construction uses the second unitary block of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecondUnitaryBlockOfPair.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecondUnitaryBlockOfPair.lean#L53-L57

import Mathlib
import Definitions.hex_04.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjSt
import Definitions.hex_ba.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecondUnitaryBlockOfPair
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Proj
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.Proj.second_unitary_block_of_pair (a b : Matrix (Fin n) (Fin n) ℂ) : u2 (kM a b) = b := by sorry

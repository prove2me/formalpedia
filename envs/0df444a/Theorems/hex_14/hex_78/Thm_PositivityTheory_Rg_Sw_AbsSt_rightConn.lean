-- Prove2me | Theorems.hex_14.hex_78.Thm_PositivityTheory_Rg_Sw_AbsSt_rightConn
-- name    : PositivityTheory.Rg.Sw.AbsSt.rightConn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:18:34.751703+00:00
-- url     : https://prove2.me/theorems/147862cf-9377-43c0-909a-d5faaba5e247
-- title:
--   Abs St: right Conn
-- statement:
--   The Abs St construction uses the right Conn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RightConn.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RightConn.lean#L12-L38

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_bc.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RightConn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open GlobalTheory.Cont

theorem PositivityTheory.Rg.Sw.AbsSt.rightConn : RightConn := by sorry

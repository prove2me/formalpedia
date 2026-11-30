-- Prove2me | Theorems.hex_0b.hex_bd.Thm_TunnellMap_GloballyRanked_DAState_proposalValid_acceptEmpty
-- name    : TunnellMap.GloballyRanked.DAState.proposalValid_acceptEmpty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:33:53.411054+00:00
-- url     : https://prove2.me/theorems/0bbde958-a72f-45d7-a9d8-d2ad7e1358c5
-- title:
--   DAState: proposal Valid accept Empty
-- statement:
--   The DAState construction uses the proposal Valid accept Empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/DeferredAcceptanceStability.lean#L82-L118
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/DeferredAcceptanceStability.lean#L82-L118

import Definitions.hex_0c.hex_ed.Def_TunnellMap_DeferredAcceptanceOutput
import Definitions.hex_1f.hex_7d.Def_TunnellMap_DeferredAcceptanceStability
set_option autoImplicit true
open TunnellMap
open TunnellMap.GloballyRanked
variable {K S T : Type*} [LinearOrder K] [Fintype S] [Fintype T]
  [DecidableEq S] [DecidableEq T]
open TunnellMap.GloballyRanked.DAState
variable (I : GloballyRanked K S T)

theorem TunnellMap.GloballyRanked.DAState.proposalValid_acceptEmpty
    (st : I.DAState) (hv : st.ProposalValid I)
    (s : S) (rest : List S) (h : st.cursor s < Fintype.card T)
    (hempty : st.held (st.nextTarget I s h) = none) :
    (st.acceptEmpty I s rest h).ProposalValid I := by sorry

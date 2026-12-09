-- Prove2me | Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
-- name    : DynApproxIdx.Main.online_fifo_controller
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:54:49.675384+00:00
-- url     : https://prove2.me/theorems/0efcae8b-1f26-563f-b9bf-d9600232a7ab
-- title:
--   A single online controller reproduces both canonical replay histories at every prefix
-- statement:
--   Feed external operations one at a time to the finite-role controller. Its live source transcript is precisely the canonical live script, and its committed background transcript is a prefix of the canonical background script, including the current round's issued batch. At every boundary the FIFO flush supplies the complete history of the new live copy. The invariant also tracks the frozen text, separate chronological edit log, phase scale, current text length, phase-local age, edit queue and distinct machine roles.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Constructive online controller and induction on all prefixes for the two-phase schedule of Appendix A. Only ghost traces carry the index of the phase.

import Definitions.hex_3e.hex_88.Def_DynApproxIdx_Main_OnlineReplayController

namespace DynApproxIdx.Main

theorem online_fifo_controller (k cap : ℕ) (σ : List Op)
    (flush : ∀ u ≤ σ.length,
      let q := phaseLength (prefixSize k σ u)
      replayQueues k σ u cap q = (copyScript k σ u (u+q) q,[]))
    (i : ℕ) (hi : i ≤ σ.length) :
    let st := onlineReplay k cap σ i
    let boundaries := phaseStarts k σ i
    ControllerMatches k σ cap i boundaries.1 boundaries.2 st.1 st.2 ∧
    ∀ o, σ[i]? = some o →
      st.2.live++[o] = (liveScript k σ (i+1)).history ∧
      ∃ remaining, (st.2.background++st.1.issue k cap o)++remaining =
        (backgroundScript k σ (i+1)).history := by sorry

end DynApproxIdx.Main

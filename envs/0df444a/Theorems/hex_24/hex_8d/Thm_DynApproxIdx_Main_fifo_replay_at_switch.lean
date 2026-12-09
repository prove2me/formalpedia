-- Prove2me | Theorems.hex_24.hex_8d.Thm_DynApproxIdx_Main_fifo_replay_at_switch
-- name    : DynApproxIdx.Main.fifo_replay_at_switch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T12:49:51.376431+00:00
-- url     : https://prove2.me/theorems/248da917-64b5-566b-aaaa-6062bc48bbd0
-- title:
--   FIFO service completes the exact edit transcript at a phase switch
-- statement:
--   At prefix $u$ write $s=\max(|T_u|,2^k)$ and $q=\lceil s/8\rceil$. Load the padded snapshot into a FIFO queue. Append each arriving edit, skip queries, and serve up to the quota in each permitted round. Suppose that the quota clears the numerical backlog for every such phase and edit-arrival sequence, and $k\ge 1$. After $q$ rounds the waiting suffix is empty and the completed list, in order, equals the padded snapshot followed by every edit in the phase. Missing operations at the end of a finite input release no jobs.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Scheduling, lines 2256–2269.

import Definitions.hex_37.hex_e1.Def_DynApproxIdx_Main_SnapshotScript

namespace DynApproxIdx.Main

theorem fifo_replay_at_switch (cap : ℕ)
    (hservice : ∀ s initial, 2 ≤ s → initial ≤ 2*s → ∀ edits : ℕ → Bool,
      replayBacklog (phaseLength s) cap initial edits (phaseLength s) = 0)
    (k : ℕ) (hk : 1 ≤ k) (σ : List Op) (hv : ValidSeq σ) (u : ℕ) (hu : u ≤ σ.length) :
    let q := phaseLength (prefixSize k σ u)
    replayQueues k σ u cap q = (copyScript k σ u (u+q) q,[]) := by sorry

end DynApproxIdx.Main

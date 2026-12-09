-- Prove2me | Theorems.hex_45.hex_12.Thm_DynApproxIdx_Main_canonical_replay_scripts
-- name    : DynApproxIdx.Main.canonical_replay_scripts
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T12:49:51.529544+00:00
-- url     : https://prove2.me/theorems/45124704-4b90-5c84-9a1b-e0d126c2d269
-- title:
--   The two canonical phase scripts fit the host width and align the current query
-- statement:
--   At external operation $j$, let $A,B$ be the live and background scripts determined by successive phase boundaries of length $\lceil s/8\rceil$. If the host word width is at least $2d$ times the external logarithmic width unit, both scripts satisfy the phase-history constraints, are active at the preceding prefix, and fit that width. If operation $j$ is a query, the final operation of $A$ is that query, and the text just before it equals the external text before operation $j$. This identifies which simulated result and pattern-reporting cost to use.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Phase boundaries, lines 2231–2239, and Length and history, lines 2270–2285. The host width comparison is an auxiliary bound for the explicit word encoding.

import Definitions.hex_37.hex_e1.Def_DynApproxIdx_Main_SnapshotScript

namespace DynApproxIdx.Main

theorem canonical_replay_scripts (k : ℕ) (σ : List Op) (hv : ValidSeq σ) (d w j : ℕ)
    (hw : (2*d) * widthReq k σ ≤ w) (hj : j ≤ σ.length) :
    let A := liveScript k σ j
    let B := backgroundScript k σ j
    ScriptAdmissible k σ d w (j-1) A ∧ ScriptAdmissible k σ d w (j-1) B ∧
    ∀ i κ pat, j = i+1 → σ[i]? = some (.qry κ pat) →
      ∃ l, A.history[l]? = some (.qry κ pat) ∧ textAt A.history l = textAt σ i ∧
        l+1 = A.history.length := by sorry

end DynApproxIdx.Main

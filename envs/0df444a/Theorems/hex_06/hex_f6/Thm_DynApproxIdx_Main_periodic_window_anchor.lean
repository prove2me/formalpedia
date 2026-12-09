-- Prove2me | Theorems.hex_06.hex_f6.Thm_DynApproxIdx_Main_periodic_window_anchor
-- name    : DynApproxIdx.Main.periodic_window_anchor
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:50:05.284426+00:00
-- url     : https://prove2.me/theorems/06f6abf7-047c-569e-8961-fe1d1232f801
-- title:
--   An optimal edit alignment preserves one prescribed copy in a window of more copies than edits
-- statement:
--   Suppose $X=A Q^n B$, $\delta_E(X,Y)\le k$, and $k<n$. Some copy of $Q$ in the specified window is aligned exactly on an optimal alignment. More precisely, for some $t<n$ and some factorization $Y=UQV$, the edit distances of $A Q^t$ to $U$ and $Q^{n-1-t} B$ to $V$ add up to $\delta_E(X,Y)$.
-- source:
--   Charalampopoulos, Ellert and Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 manuscript, proof of Claim 7.9, PDF p. 35, lines 1299–1310. This statement isolates the pigeonhole argument for every periodic window and includes the optimal prefix/suffix cost equality.

import Mathlib
import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings
import Definitions.hex_44.hex_f9.Def_DynApproxIdx_Main_Periodic

namespace DynApproxIdx.Main

open PMEdits.Main

theorem periodic_window_anchor (Q pre post Y : List ℕ) (k n : ℕ)
    (hn : k < n) (hcost : ed (pre ++ qpow Q n ++ post) Y ≤ k) :
    ∃ (t : ℕ) (U V : List ℕ), t < n ∧ Y = U ++ Q ++ V ∧
      ed (pre ++ qpow Q n ++ post) Y =
        ed (pre ++ qpow Q t) U + ed (qpow Q (n-1-t) ++ post) V := by sorry

end DynApproxIdx.Main

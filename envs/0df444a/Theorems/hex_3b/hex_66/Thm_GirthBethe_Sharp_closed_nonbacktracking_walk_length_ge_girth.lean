-- Prove2me | Theorems.hex_3b.hex_66.Thm_GirthBethe_Sharp_closed_nonbacktracking_walk_length_ge_girth
-- name    : GirthBethe.Sharp.closed_nonbacktracking_walk_length_ge_girth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:53:40.646891+00:00
-- url     : https://prove2.me/theorems/3b662eaa-05d5-5f11-b073-312b63e90129
-- title:
--   Closed non-backtracking walks have length at least the girth
-- statement:
--   Let $G$ be a simple graph of girth at least $g$, and let $w = (w_0, \dots, w_\ell)$ be a closed walk ($w_\ell = w_0$) of positive length $\ell \ge 1$ which is non-backtracking, i.e. $w_{i+2} \ne w_i$ for all $0 \le i \le \ell-2$. Then
--
--   $$\ell \ge g.$$
--
--   This is the statement 'every nonempty closed nonbacktracking walk in $G$ has length at least $g$, since such a walk contains a simple cycle' from the proof of Proposition 4.6; it converts the girth assumption into a lower bound on the number of steps needed to return to the fixed vertex $\star$.
--
--   **Formalization Note** Non-backtracking is expressed through `getVert`; the girth bound is $(g:\mathbb N_\infty) \le$ `egirth`.
-- source:
--   Jain–Dong, Optimal girth-dependent bounds for the Bethe approximation of the permanent (STOC 2027 submission #705), §4.2 'Using the girth', proof of Proposition 4.6, p. 15: 'Every nonempty closed nonbacktracking walk in G has length at least g, since such a walk contains a simple cycle.'

import Mathlib

namespace GirthBethe.Sharp

/-- Every nonempty closed non-backtracking walk has length at least the girth
(§4.2 of Jain–Dong, proof of Proposition 4.6). -/
theorem closed_nonbacktracking_walk_length_ge_girth {V : Type*} {G : SimpleGraph V} (g : ℕ)
    (hg : (g : ℕ∞) ≤ G.egirth) {u : V} (w : G.Walk u u)
    (hnb : ∀ i, i + 2 ≤ w.length → w.getVert (i + 2) ≠ w.getVert i)
    (hw : 1 ≤ w.length) : g ≤ w.length := by sorry

end GirthBethe.Sharp

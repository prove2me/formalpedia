-- Prove2me | Theorems.hex_17.hex_62.Thm_ChenCapacityTerminals_Exact_AppB_heavy_path_excluded
-- name    : ChenCapacityTerminals.Exact.AppB.heavy_path_excluded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:24:04.446237+00:00
-- url     : https://prove2.me/theorems/17621400-f78f-5108-bc42-133d0191cf90
-- title:
--   Proposition B.1: a sink side containing a vertex $H$-reachable from $r$ pays at least $H$
-- statement:
--   This is the exclusion principle used in "The optimal cut" of the proof of Proposition B.1: "A rooted side of cost at most $L$ cannot contain a vertex reached from $r$ by a path of $H$-arcs."
--
--   Let the arcs $e$ have nonnegative capacities $c(e)$, and let $f(X)$ be the capacity entering $X$. Let $X$ be a rooted sink side ($r\notin X$) containing a vertex $v$ that is reached from $r$ by a directed path of arcs each of capacity at least $H$. Then
--   $$f(X)\ge H .$$
--   With $H=10L>L$, a rooted side of cost at most $L$ therefore contains no such vertex. In the construction this excludes the guards, each $p$, $q$, $o_i$, each bridge leaf, and the padding vertices reached by heavy arcs.
--
--   **Formalization Note.** Reachability by $H$-arcs is `Relation.ReflTransGen` of the relation "some arc of capacity at least $H$ goes from $x$ to $y$".
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1, 'The optimal cut': 'A rooted side of cost at most L cannot contain a vertex reached from r by a path of H-arcs.' (H = 10L).

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppB

open Finset in
theorem heavy_path_excluded {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (r : V) (H : ℝ) (X : Finset V) (hr : r ∉ X) (v : V) (hv : v ∈ X)
    -- v is reached from r by a path of H-arcs (arcs of capacity at least H)
    (hpath : Relation.ReflTransGen (fun x y => ∃ e ∈ arcs, tl e = x ∧ hd e = y ∧ H ≤ c e) r v) :
    -- then X pays at least H
    H ≤ arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0 := by sorry

end ChenCapacityTerminals.Exact.AppB

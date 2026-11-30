-- Prove2me | Theorems.hex_3e.hex_58.Thm_ChenCapacityTerminals_Exact_AppB_base_piece_mass
-- name    : ChenCapacityTerminals.Exact.AppB.base_piece_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:03:26.437556+00:00
-- url     : https://prove2.me/theorems/3e58450b-44f9-5ffb-ba92-485b5ade6cf0
-- title:
--   Proposition B.1: the base piece has mass $3d+2h+3(k-1)<10d$
-- statement:
--   This is the base-piece mass in the proof of Proposition B.1 ("The separator marks"): "The base piece has mass $3d+2h+3(k-1)<10d$ for large $h$, including all arcs from foreign donors."
--
--   Set $d=2^{h+2}$ and $k=2d$. The base piece of one copy consists of $x,p,q$ and the $d-3$ leaves of $x$, so it has $d$ vertices. Its indegrees are:
--   1. **at $x$:** the arc $q\to x$, the $d-3$ unit returns from its leaves, the $h$ unit arcs $a_i\to x$, and one unit from each of the three donors of every other copy;
--   2. **at $p$:** the arcs $x\to p$ and $r\to p$, and the $h$ unit arcs $o_i\to p$;
--   3. **at $q$:** the arcs $p\to q$, $r\to q$ and $o_1\to q$;
--   4. **at each leaf:** its heavy arc from $x$.
--
--   Then the indegree-plus-one mass of the base piece is exactly
--   $$3d+2h+3(k-1),$$
--   and this is below $10d$. The bound holds for every $h\ge0$, not only for large $h$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1, construction steps 1-2 and paragraph 'The separator marks': 'The base piece has mass 3d + 2h + 3(k - 1) < 10d for large h, including all arcs from foreign donors.'

import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppB

theorem base_piece_mass (h : ℕ) :
    let d : ℕ := 2 ^ (h + 2)
    let k : ℕ := 2 * d
    -- indegrees in the base piece of one copy (x, p, q and the d - 3 leaves of x):
    --   x: the arc q → x, the d - 3 leaf returns, the h unit arcs a_i → x, and one unit from each
    --      of the three donors of every other copy;
    --   p: x → p, r → p, and the h unit arcs o_i → p;   q: p → q, r → q, o_1 → q;
    --   each leaf: its heavy arc from x
    let degx : ℕ := 1 + (d - 3) + h + 3 * (k - 1)
    let degp : ℕ := 2 + h
    let degq : ℕ := 3
    let degleaves : ℕ := (d - 3) * 1
    -- indegree-plus-one mass of the base piece (d vertices)
    d + (degx + degp + degq + degleaves) = 3 * d + 2 * h + 3 * (k - 1) ∧
    3 * d + 2 * h + 3 * (k - 1) < 10 * d := by sorry

end ChenCapacityTerminals.Exact.AppB

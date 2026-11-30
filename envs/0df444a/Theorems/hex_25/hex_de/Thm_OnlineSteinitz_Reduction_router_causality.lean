-- Prove2me | Theorems.hex_25.hex_de.Thm_OnlineSteinitz_Reduction_router_causality
-- name    : OnlineSteinitz.Reduction.router_causality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:40.661637+00:00
-- url     : https://prove2.me/theorems/25de67d7-d60e-49ed-9f27-79aa88f51a38
-- title:
--   Placements of Algorithm 1 are irrevocable and causal
-- statement:
--   Let $x_0,x_1,\dots$ be a stream routed by Algorithm 1 with fixed signers and tapes, and let $n$ be at most its length. Then
--
--   1. the first $n$ placement records of the run on the whole stream coincide with the placement records of the run on the prefix $x_0,\dots,x_{n-1}$;
--   2. if two streams agree on their first $n$ entries, the runs on these two prefixes produce identical placement records.
--
--   Thus an assignment, once made, is never revised, and it depends only on the vectors seen so far: the router is an online algorithm. This is the causality clause of Theorem 2.1.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, §2.1 Algorithm 1 (p.5) and Theorem 2.1 (p.6)

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem router_causality {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (xs ys : List E) (n : ℕ) (hn : n ≤ xs.length) :
    (execute rules ω xs).placed.take n = (execute rules ω (xs.take n)).placed ∧
      (xs.take n = ys.take n →
        (execute rules ω (xs.take n)).placed = (execute rules ω (ys.take n)).placed) := by sorry

end OnlineSteinitz.Reduction

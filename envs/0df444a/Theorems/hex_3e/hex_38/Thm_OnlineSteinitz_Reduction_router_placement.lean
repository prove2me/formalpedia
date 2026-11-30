-- Prove2me | Theorems.hex_3e.hex_38.Thm_OnlineSteinitz_Reduction_router_placement
-- name    : OnlineSteinitz.Reduction.router_placement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:29.555333+00:00
-- url     : https://prove2.me/theorems/3e387e33-c58d-4363-a2ba-379c7f44b58d
-- title:
--   Algorithm 1 places every arrival immediately in an unused slot
-- statement:
--   Let $T\ge 0$ be the horizon and let $x_0,\dots,x_{n-1}$ be any stream of length $n\le T$ in an arbitrary type $E$, routed by Algorithm 1 (the quota-repaired position tree over the slots $\{0,\dots,T-1\}$) with arbitrary node signers and arbitrary fixed tapes. Write $(p_t,x_t)$ for the placement record of arrival $t$. Then
--
--   1. the recorded vectors are exactly the input stream, in arrival order;
--   2. the slots $p_0,\dots,p_{n-1}$ are pairwise distinct;
--   3. every slot satisfies $p_t<T$.
--
--   This is the legality half of the first sentence of Theorem 2.1: each vector is assigned immediately to an unused position, for every legal partial stream and without any norm assumption.
--
--   **Formalization Note** The run is `execute rules ω xs`; its field `placed` lists the pairs (slot, vector).
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, §2.1 Algorithm 1 (p.5) and Theorem 2.1, first sentence (p.6)

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem router_placement {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (xs : List E) (hxs : xs.length ≤ T) :
    (execute rules ω xs).placed.map Prod.snd = xs ∧
      ((execute rules ω xs).placed.map Prod.fst).Nodup ∧
      (∀ p ∈ (execute rules ω xs).placed, p.1 < T) := by sorry

end OnlineSteinitz.Reduction

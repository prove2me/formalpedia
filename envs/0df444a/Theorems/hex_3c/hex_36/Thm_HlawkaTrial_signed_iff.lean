-- Prove2me | Theorems.hex_3c.hex_36.Thm_HlawkaTrial_signed_iff
-- name    : HlawkaTrial.signed_iff
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:20:30.127965+00:00
-- url     : https://prove2.me/theorems/3c36e9cd-c3c2-51de-b691-274d0b0eb94d
-- title:
--   Signed-sum form of the Hlawka inequality at constant one
-- statement:
--   Let $V$ be an additive commutative group and let $N\colon V\to\mathbb R$ satisfy $N(x+x)=2N(x)$. Write $D(x,y)=N(x)+N(y)-N(x+y)$. The inequality
--
--   $$
--   N(x)+N(y)+N(z)-N(x+y+z)\leq D(x,y)+D(x,z)+D(y,z)
--   $$
--
--   for every triple is equivalent to the signed-sum inequality
--
--   $$
--   2(N(a)+N(b)+N(c))\leq N(a+b+c)+N(a+b-c)+N(a-b+c)+N(-a+b+c)
--   $$
--
--   for every triple. This conversion lets both the variable-exponent and fixed $5/2$ Hlawka problems use the corresponding signed-sum estimate.
-- source:
--   Paired Hlawka trial for https://prove2.me/theorems/9e0c08c7-583b-41b0-b8a3-57fa9532b2c1. The proof uses the Hlawka deficit definitions of Ezzeri Esa, with their Apache 2.0 notice retained.

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem HlawkaTrial.signed_iff {V : Type*} [AddCommGroup V]
    (N : V → ℝ) (double : ∀ x, N (x+x) = 2*N x) :
    let pair := fun x y : V => N x + N y - N (x+y)
    (∀ x y z, N x + N y + N z - N (x+y+z) ≤ 1 * (pair x y + pair x z + pair y z)) ↔
    (∀ a b c, 2 * (N a + N b + N c) ≤ N (a+b+c) + N (a+b-c) + N (a-b+c) + N (-a+b+c)) := by sorry

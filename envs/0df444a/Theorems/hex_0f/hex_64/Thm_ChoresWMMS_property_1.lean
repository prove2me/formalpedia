-- Prove2me | Theorems.hex_0f.hex_64.Thm_ChoresWMMS_property_1
-- name    : ChoresWMMS.property_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:09:16.832832+00:00
-- url     : https://prove2.me/theorems/0f64ad7e-9629-5d0d-96ef-60cb03c42378
-- title:
--   Property 1 (Theorem 4): items of $T'_i$ can be moved to $G_i$ at no cost
-- statement:
--   This is Property 1 in the proof of Theorem 4 (Appendix C.1): an item of $T'_i$ can be moved to an agent of $G_i$ at no cost to anyone.
--
--   Consider the instance of Theorem 4 with groups $G_1,\dots,G_k$ and item blocks $M_1,\dots,M_k$. For $i\ge2$, $M_i^1$ is split into $T_i$, its first $|T_i|$ items, and $T'_i=M_i^1\setminus T_i$. Agents of $G_i$ pay $0$ for every item of $T'_i$. Let $X=(f(c,x))$ be a fractional allocation: $0\le f(c,x)\le1$ and $\sum_c f(c,x)=1$ for every item $x$. Agent $c$'s cost is $\sum_x v_c(x)f(c,x)$.
--
--   Let $e\in T'_i$, let $a'$ be an agent not in $G_i$, and let $b\in G_i$. Then there is a fractional allocation $X'=(f'(c,x))$ such that
--
--   1. no agent's cost increases: for every agent $c$,
--   $$
--   \sum_x v_c(x)\,f'(c,x)\le\sum_x v_c(x)\,f(c,x);
--   $$
--   2. $f'(a',e)=0$ and $f'(b,e)=f(b,e)+f(a',e)$;
--   3. every other entry is unchanged: $f'(c,x)=f(c,x)$ whenever $x\ne e$ or $c\notin\{a',b\}$.
--
--   Together with Property 2, this lets the proof of Theorem 4 assume without loss of generality that $X$ is in the normal form of Observation 2.
--
--   **Formalization Note.** The item $e$ is written `Sum.inr ⟨g, Sum.inl p⟩`. Here $g+2=i$ places it in $M_i^1$, and $|T_i|\le p$ places it in $T'_i$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1 (Proof of Theorem 4), p. 32, Property 1

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

theorem property_1 (k : ℕ) [NeZero k] (X : FractionalAllocation (T4Agent k) (T4Item k))
    (i : ℕ) (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)) (hg : g.val + 2 = i)
    (hp : T4.tSize k i ≤ p.val) (a' b : T4Agent k) (ha' : T4.agentGroup a' ≠ i)
    (hb : T4.agentGroup b = i) :
    ∃ X' : FractionalAllocation (T4Agent k) (T4Item k),
      (∀ c, fracCost (thm4Instance k) X' c ≤ fracCost (thm4Instance k) X c) ∧
      X'.f a' (Sum.inr ⟨g, Sum.inl p⟩) = 0 ∧
      X'.f b (Sum.inr ⟨g, Sum.inl p⟩) =
        X.f b (Sum.inr ⟨g, Sum.inl p⟩) + X.f a' (Sum.inr ⟨g, Sum.inl p⟩) ∧
      (∀ c x, ((c ≠ a' ∧ c ≠ b) ∨ x ≠ Sum.inr ⟨g, Sum.inl p⟩) → X'.f c x = X.f c x) := by sorry

end ChoresWMMS

-- Prove2me | Theorems.hex_22.hex_47.Thm_SPGT_S16_crst_16_1_c1_far
-- name    : SPGT.S16.crst_16_1_c1_far
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:32:06.367899+00:00
-- url     : https://prove2.me/theorems/2247fe27-f102-5e80-82ba-5c9cf17ae1c5
-- title:
--   CRST 16.1, claim (1): $v$ has no neighbour in the far part of the rim
-- statement:
--   Let $G\in\mathcal F_6$. Let $C=c_0c_1\cdots c_{n-1}$ be a hole of $G$ of length $n\ge 6$ (indices modulo $n$). Let $Y$ be a nonempty anticonnected set disjoint from $V(C)$, and let $v\notin V(C)\cup Y$ be a vertex that is not $Y$-complete. Suppose the following:
--
--   1. $v$ is adjacent to $c_0$ and to $c_d$, where $2\le d\le n-2$, and to no internal vertex of the path $P=c_0\text{-}c_1\text{-}\cdots\text{-}c_d$;
--   2. the only $Y$-complete vertices of $P$ are $c_i$ and $c_{i+1}$, where $i$ is even and $i+1<d$;
--   3. some vertex $c_t$ with $d+2\le t\le n-2$ is $Y$-complete;
--   4. (minimality of $Y$) if some $y\in Y$ is nonadjacent to $v$ and its only neighbours in $P$ are $c_i$ and $c_{i+1}$, then $Y=\{y\}$.
--
--   Then $v$ has no neighbour $c_t$ with $d+2\le t\le n-2$; that is, the hypotheses together with such a neighbour are contradictory.
--
--   This is part of claim (1) in the proof of CRST 16.1 (Chudnovsky–Robertson–Seymour–Thomas, *The strong perfect graph theorem*, Annals of Math. 164 (2006), p. 167). Writing $p_t=c_{t-1}$ and $j=d+1$, it is the situation reached after $Y'$ has been chosen and normalised. Here $Y'$ is taken minimal among the anticonnected subsets of the hub $Y$ that have an odd number of complete edges in $P$ and to which $v$ is not complete. That last requirement is what makes the paper's application of 2.3 to the hole $v\text{-}p_1\text{-}\cdots\text{-}p_j\text{-}v$ valid.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. Math. 164 (2006) 51–229, §16, proof of 16.1, claim (1), p. 167 (paragraph 'Suppose that v has a neighbour in {p_{j+2},...,p_{n-1}}')

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem crst_16_1_c1_far {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : F6 G)
    (c : ℕ → V) (n : ℕ) (hn : 6 ≤ n) (hper : ∀ t, c (t + n) = c t)
    (hinj : ∀ a b, c a = c b → a % n = b % n)
    (hadj : ∀ a b, G.Adj (c a) (c b) ↔ ((a + 1) % n = b % n ∨ (b + 1) % n = a % n))
    (Y : Set V) (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYC : ∀ t, c t ∉ Y)
    (v : V) (hvC : ∀ t, c t ≠ v) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    (d i : ℕ) (hd2 : 2 ≤ d) (hdn : d + 2 ≤ n) (hv0 : G.Adj v (c 0)) (hvd : G.Adj v (c d))
    (hvint : ∀ t, 0 < t → t < d → ¬ G.Adj v (c t))
    (hid : i + 1 < d) (hie : Even i)
    (hYP : ∀ t, t ≤ d → (IsCompleteTo G (c t) Y ↔ t = i ∨ t = i + 1))
    (hfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ IsCompleteTo G (c t) Y)
    (hmin : ∀ y ∈ Y, (∀ t, t ≤ d → (G.Adj y (c t) ↔ t = i ∨ t = i + 1)) → ¬ G.Adj y v →
      Y = {y})
    (hvfar : ∃ t, d + 2 ≤ t ∧ t + 2 ≤ n ∧ G.Adj v (c t)) : False := by sorry

end SPGT.S16

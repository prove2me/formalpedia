-- Prove2me | Theorems.hex_33.hex_18.Thm_SPGT_S16_crst_16_2_path
-- name    : SPGT.S16.crst_16_2_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:58:17.225136+00:00
-- url     : https://prove2.me/theorems/33184ebc-5c77-5ff0-9f23-4924f65f3127
-- title:
--   CRST 16.2, path case: a minimal path between opposite wheel-parities cannot exist
-- statement:
--   This is the core of the proof of CRST 16.2 (the case where the connected set $F$ is the interior of a path).
--
--   Let $G \in \mathcal F_6$ and let $(C, Y)$ be a wheel in $G$: $C$ is a hole of length at least $6$, $Y$ is a nonempty anticonnected set disjoint from $V(C)$, and $C$ has two disjoint $Y$-complete edges. Let $x_1, x_2 \in V(C)$ be nonadjacent vertices of opposite wheel-parity, and let
--
--   $$P = x_1 \text{-} f_1 \text{-} \cdots \text{-} f_k \text{-} x_2$$
--
--   be an induced path of $G$ with $k \ge 2$, whose interior $F = \{f_1, \dots, f_k\}$ is disjoint from $V(C) \cup Y$ and contains no $Y$-complete vertex. Let $X_1$ be the set of attachments in $C$ of $F \setminus \{f_k\}$ and $X_2$ the set of attachments of $F \setminus \{f_1\}$. Suppose that for $i = 1, 2$ either all members of $X_i$ have the same wheel-parity, or the members of $X_i$ are pairwise adjacent. Then this configuration is impossible:
--
--   $$\text{(no such } G, C, Y, P \text{ exist).}$$
--
--   In the proof of 16.2 the hypothesis on $X_1, X_2$ comes from the minimality of $F$; the statement collects claims (2)–(5) of that proof, each of which ends in a contradiction (via 2.2, 2.3, 2.4, 13.6, 15.3 and the absence of long prisms).
--
--   **Formalization Note** The rim is a cyclic list `cl`; wheel-parity is `SameWheelParity`, defined via the number of $Y$-complete rim edges on a rim path. The path $P$ is the list `x1 :: fs ++ [x2]`, so $F \setminus \{f_k\}$ is `fs.dropLast` and $F \setminus \{f_1\}$ is `fs.tail`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02 , pp. 169-172, proof of 16.2, claims (2)-(5)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem crst_16_2_path {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y)
    (x1 x2 : V) (fs : List V) (hx1 : x1 ∈ cl) (hx2 : x2 ∈ cl) (hx12 : ¬ G.Adj x1 x2)
    (hpar : ¬ SameWheelParity G cl Y x1 x2)
    (hP : IsInducedPath G (x1 :: fs ++ [x2])) (hk : 2 ≤ fs.length)
    (hfC : ∀ f ∈ fs, f ∉ cl) (hfY : ∀ f ∈ fs, f ∉ Y) (hfn : ∀ f ∈ fs, ¬ IsCompleteTo G f Y)
    (hX1 : (∀ u ∈ cl, ∀ w ∈ cl, (∃ f ∈ fs.dropLast, G.Adj f u) → (∃ f ∈ fs.dropLast, G.Adj f w) →
              SameWheelParity G cl Y u w) ∨
           (∀ u ∈ cl, ∀ w ∈ cl, (∃ f ∈ fs.dropLast, G.Adj f u) → (∃ f ∈ fs.dropLast, G.Adj f w) →
              u ≠ w → G.Adj u w))
    (hX2 : (∀ u ∈ cl, ∀ w ∈ cl, (∃ f ∈ fs.tail, G.Adj f u) → (∃ f ∈ fs.tail, G.Adj f w) →
              SameWheelParity G cl Y u w) ∨
           (∀ u ∈ cl, ∀ w ∈ cl, (∃ f ∈ fs.tail, G.Adj f u) → (∃ f ∈ fs.tail, G.Adj f w) →
              u ≠ w → G.Adj u w)) :
    False := by sorry

end SPGT.S16

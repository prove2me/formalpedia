-- Prove2me | Theorems.hex_41.hex_98.Thm_SPGT_S16_crst_16_2_final
-- name    : SPGT.S16.crst_16_2_final
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:16:42.986331+00:00
-- url     : https://prove2.me/theorems/4198df3c-4e94-5ad7-919e-60760dbe1bcf
-- title:
--   CRST 16.2, final step: the path configuration with $N(f_1)\cap C=\{x_1\}$ is impossible
-- statement:
--   Let $G \in \mathcal F_6$ and let $(C, Y)$ be a wheel in $G$: $C$ is a hole of length $n \ge 6$, $Y$ is a nonempty anticonnected set disjoint from $V(C)$, and $C$ has two disjoint $Y$-complete edges. Let $x_1, x_2 \in V(C)$ be nonadjacent vertices of opposite wheel-parity, and let
--
--   $$P = x_1 \text{-} f_1 \text{-} \cdots \text{-} f_k \text{-} x_2 \qquad (k \ge 2)$$
--
--   be an induced path whose interior $F = \{f_1, \dots, f_k\}$ is disjoint from $V(C) \cup Y$ and contains no $Y$-complete vertex. Write $X_1$ for the set of attachments in $C$ of $F \setminus \{f_k\}$ and $X_2$ for that of $F \setminus \{f_1\}$.
--
--   Suppose that $x_1$ is the only neighbour of $f_1$ in $C$, every neighbour of $f_k$ in $C$ has the wheel-parity of $x_2$, and $f_2, \dots, f_{k-1}$ have no neighbours in $C$. Then this configuration cannot occur:
--
--   $$\text{(no such } G, C, Y, P \text{ exist).}$$
--
--   This is the final part of the proof of 16.2 (after claim (4)), including claim (5).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02 , p. 172, proof of 16.2, claim (5) and the concluding paragraph

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem crst_16_2_final {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y)
    (x1 x2 : V) (fs : List V) (hx1 : x1 ∈ cl) (hx2 : x2 ∈ cl) (hx12 : ¬ G.Adj x1 x2)
    (hpar : ¬ SameWheelParity G cl Y x1 x2)
    (hP : IsInducedPath G (x1 :: fs ++ [x2])) (hk : 2 ≤ fs.length)
    (hfC : ∀ f ∈ fs, f ∉ cl) (hfY : ∀ f ∈ fs, f ∉ Y) (hfn : ∀ f ∈ fs, ¬ IsCompleteTo G f Y)
    (f1 fk : V) (hf1 : fs.head? = some f1) (hfk : fs.getLast? = some fk)
    (hA1 : ∀ u ∈ cl, G.Adj f1 u → u = x1)
    (hA2 : ∀ u ∈ cl, G.Adj fk u → SameWheelParity G cl Y u x2)
    (hint : ∀ i f, 1 ≤ i → i + 1 < fs.length → fs[i]? = some f → ∀ u ∈ cl, ¬ G.Adj f u) :
    False := by sorry

end SPGT.S16

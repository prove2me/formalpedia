-- Prove2me | Theorems.hex_0a.hex_9e.Thm_SPGT_S15_crst_15_5
-- name    : SPGT.S15.crst_15_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:26:04.034401+00:00
-- url     : https://prove2.me/theorems/0a9e3aaa-729d-5aa1-9335-b07b98a9a752
-- title:
--   CRST 15.5: subpaths of a hole between $X$-complete vertices are even
-- statement:
--   Let $G\in\mathcal F_6$ (Berge, no appearance of $K_4$ in $G$ or $\overline G$, no long prism in $G$ or $\overline G$, no double diamond in $G$). Let $C$ be a hole of $G$ and let $X\subseteq V(G)\setminus V(C)$ be anticonnected. Let $P$ be a path contained in $C$, of length greater than $1$, whose two ends are $X$-complete and whose internal vertices are not $X$-complete. Then
--
--   $$P \text{ has even length.}$$
--
--   This strengthens CRST 2.3 for graphs in $\mathcal F_6$ and is used repeatedly in the proof of 15.6.
--
--   **Formalization Note** The path is $c_i,c_{i+1},\dots,c_{i+k}$ (indices modulo $|C|$, via `SPGT.cyc`) with $2\le k$ and $k+2\le|C|$, the latter expressing that $P$ is an induced path (its ends are not adjacent along $C$).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Mathematics 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02, Section 15, statement 15.5 (p. 164)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

namespace SPGT.S15

theorem crst_15_5 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : SPGT.F6 G)
    (C : List V) (hC : IsHole G C) (X : Set V) (hX : IsConnectedSet Gᶜ X)
    (hCX : ∀ v ∈ C, v ∉ X) (i k : ℕ) (hi : i < C.length) (hk2 : 2 ≤ k) (hkC : k + 2 ≤ C.length)
    (hends : ∀ v, (SPGT.cyc C i 0 = some v ∨ SPGT.cyc C i k = some v) → IsCompleteTo G v X)
    (hint : ∀ t v, 0 < t → t < k → SPGT.cyc C i t = some v → ¬ IsCompleteTo G v X) :
    Even k := by sorry

end SPGT.S15

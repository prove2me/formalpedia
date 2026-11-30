-- Prove2me | Theorems.hex_3c.hex_d4.Thm_CountingLinExt33_partial_patterns
-- name    : CountingLinExt33.partial_patterns
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:19:21.688645+00:00
-- url     : https://prove2.me/theorems/3cd485cf-429d-5dd3-a8ca-030f69c6f4dd
-- title:
--   §3.2 — acyclic partial patterns extend to compatible patterns; at most $N_0$ per level
-- statement:
--   Let $P=(V,<_P)$ be a poset on $n$ elements, $B\subseteq V$ an antichain and $X=V\setminus B$ the core. For $v\in B$ let $D_v=\{x\in X:x<_Pv\}$ and $S_v=\{x\in X:v<_Px\}$, and let $\Lambda=\bigcup_vD_v$, $Y=\bigcup_vS_v$. A **pattern** $g$ selects $g(v)\in S_v$ for each $v\in B$ with $S_v\neq\varnothing$; it is **compatible** if $P$ together with the relations $g(v)<y$ ($y\in S_v\setminus\{g(v)\}$) is acyclic, and then $P_g$ is the transitive closure.
--
--   Let $T$ be a set of elements $v\in B$ with $S_v\neq\varnothing$. A **partial assignment on $T$** selects $g(v)\in S_v$ for $v\in T$; it is **acyclic** if the relations (4) of the elements of $T$ added to $P$ create no directed cycle. Then:
--
--   1. every acyclic partial assignment on $T$ extends to at least one compatible full pattern;
--   2. the number of acyclic partial assignments on $T$ is at most $N_0$, the total number of compatible full patterns;
--   3. $N_0\ge 1$.
--
--   **Formalization Note** The running-time conclusion drawn from this in the source (the backtracking search takes $O^*(N_0)$ time) is part of the algorithmic milestones, not of this statement.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.2, p. 4 ("Enumerating compatible patterns")

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem partial_patterns (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (T : Finset (Fin n)) (hT : T ⊆ active P B) :
    (∀ g : Fin n → Option (Fin n), IsPartialPattern P B T g → AugAcyclic P B g →
        ∃ g' : Fin n → Option (Fin n), Compatible P B g' ∧ ∀ v ∈ T, g' v = g v) ∧
    Set.ncard {g : Fin n → Option (Fin n) | IsPartialPattern P B T g ∧ AugAcyclic P B g}
        ≤ numCompatible P B ∧
    1 ≤ numCompatible P B := by sorry

end CountingLinExt33

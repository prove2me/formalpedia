-- Prove2me | Theorems.hex_45.hex_82.Thm_AgnosticTNS_Aux_LEN_normalised_length_le
-- name    : AgnosticTNS.Aux.LEN.normalised_length_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:45:11.937229+00:00
-- url     : https://prove2.me/theorems/45828ffd-79b8-5c50-99ad-e0072ed82a82
-- title:
--   A normalised learning sequence has length at most $2n-1$
-- statement:
--   Let $\mathcal L=(S_i,I_i,F_i)_{i=1}^L$ be a learning sequence for a graph on the vertex set $[n]$ (Definition 2.3). Call $\mathcal L$ *normalised* if no step has $F_i=\emptyset$ and $|I_i|=1$, i.e. no step merely repeats its unique child. Then
--
--   $$
--   L \le 2n-1 .
--   $$
--
--   The fresh sets $F_i$ are pairwise disjoint subsets of $[n]$, so at most $n$ steps introduce a fresh vertex. Every other step of a normalised sequence has at least two children, and the dependency tree on $[L]$ has $L-1$ edges. This bound on the length is used in the copy and time bounds of the sequence learners.
--
--   **Formalization Note** `IsNormalised` is the published predicate of Remark 2.6; the subtraction $2n-1$ is in $\mathbb N$ (a learning sequence exists only for $n\ge1$, since $S_L=[n]$ is nonempty).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 2.6 (Length of a learning sequence), p.14

import Mathlib
import Definitions.hex_01.hex_71.Def_AgnosticTNS_Supplement_IsNormalised
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.LEN

theorem normalised_length_le {n : ℕ} (Ls : LearningSequence n) (hN : IsNormalised Ls) :
    Ls.L ≤ 2 * n - 1 := by sorry

end AgnosticTNS.Aux.LEN

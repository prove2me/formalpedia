-- Prove2me | Theorems.hex_15.hex_d6.Thm_Noncomputability_Advances_separation_from_constructions
-- name    : Noncomputability.Advances.separation_from_constructions
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:15:28.38357+00:00
-- url     : https://prove2.me/theorems/15d6af1a-4f23-57c5-833f-c5236779fb7c
-- title:
--   Reduction of overlap separation to strict entropy lower bounds
-- statement:
--   Assume two uniform constructions. First, a program is mapped computably to a finite permutation test whose value is one exactly when the program halts on zero. Second, a computably described family of such tests has a computable real rational channel simulation. Its minimum output entropy per use tracks the rejection probability times a growing scale, up to a baseline approximable within one bit and bounded errors uniform in the blocklength. The upper estimate is available at every stage and the converse for every sufficiently large stage of each test.
--
--   **Conclusion**
--
--   The input consists of a nonzero real rational orthogonal projection $\Pi$ with both bipartite dimensions and a nonnegative rational rate $R$. For $n\ge1$ let $\omega_n(R)$ be the largest squared projection norm onto the range of $\Pi^{\otimes n}$ among unit vectors of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across the two groups of registers. Write $\Lambda(R)$ for the least nonnegative base with $\omega_n(R)\le\Lambda(R)^n$ for every $n\ge1$.
--
--   No computably enumerable acceptance test simultaneously satisfies
--
--   $$
--   \begin{aligned}
--   \Lambda(R)<1 &\ \Longrightarrow\ \text{accept},\\
--   \lim_{n\to\infty}\omega_n(R)=1 &\ \Longrightarrow\ \text{never accept}.
--   \end{aligned}
--   $$
--
--   The test may do anything when neither condition holds. Thus impossibility persists even after dropping the requirement to classify every instance with base one.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, proof of Corollary 7, lines 2119–2125. This is the reduction with the construction hypotheses explicit.

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.separation_from_constructions (tests : HardTests) (entropy : EntropyConstruction) :
    ¬ SeparatesOverlap := by sorry

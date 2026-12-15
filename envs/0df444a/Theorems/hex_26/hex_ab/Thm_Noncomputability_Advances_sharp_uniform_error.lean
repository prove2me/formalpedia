-- Prove2me | Theorems.hex_26.hex_ab.Thm_Noncomputability_Advances_sharp_uniform_error
-- name    : Noncomputability.Advances.sharp_uniform_error
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:13:01.623479+00:00
-- url     : https://prove2.me/theorems/26abcc85-4a7c-593c-b8c0-7ae194c83fad
-- title:
--   The optimal uniform error for estimating the overlap base is $1/2$
-- statement:
--   The input consists of a nonzero real rational orthogonal projection $\Pi$ with both bipartite dimensions and a nonnegative rational rate $R$. For $n\ge1$ let $\omega_n(R)$ be the largest squared projection norm onto the range of $\Pi^{\otimes n}$ among unit vectors of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across the two groups of registers. Write $\Lambda(R)$ for the least nonnegative base with $\omega_n(R)\le\Lambda(R)^n$ for every $n\ge1$.
--
--   For a fixed real error $\varepsilon$, a single algorithm halting on every valid input and returning a rational estimate $x$ exists exactly in the following range.
--
--   $$
--   \bigl(\text{uniform estimation with } |x-\Lambda(R)|\le\varepsilon\bigr)
--   \quad\Longleftrightarrow\quad
--   \varepsilon\ge\tfrac12.
--   $$
--
--   The constant estimate $1/2$ is therefore optimal for worst-case additive error.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Corollary 7, lines 2096–2105 and 2134–2141.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.sharp_uniform_error (ε : ℝ) : EstimatesBase ε ↔ 1 / 2 ≤ ε := by sorry

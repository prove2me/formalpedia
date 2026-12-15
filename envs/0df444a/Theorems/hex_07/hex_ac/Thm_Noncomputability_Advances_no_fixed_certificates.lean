-- Prove2me | Theorems.hex_07.hex_ac.Thm_Noncomputability_Advances_no_fixed_certificates
-- name    : Noncomputability.Advances.no_fixed_certificates
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:11:35.260722+00:00
-- url     : https://prove2.me/theorems/07ac0396-e5e3-55e6-967b-5f4d02269f96
-- title:
--   A prescribed exponential base still admits no complete enumerable test
-- statement:
--   The input consists of a nonzero real rational orthogonal projection $\Pi$ with both bipartite dimensions and a nonnegative rational rate $R$. For $n\ge1$ let $\omega_n(R)$ be the largest squared projection norm onto the range of $\Pi^{\otimes n}$ among unit vectors of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across the two groups of registers. Write $\Lambda(R)$ for the least nonnegative base with $\omega_n(R)\le\Lambda(R)^n$ for every $n\ge1$.
--
--   For every fixed rational $b$ with $0<b<1$, no computably enumerable predicate is correct on all valid inputs for the condition
--
--   $$
--   \Lambda(R)\le b,
--   \quad\text{equivalently}\quad
--   \forall n\ge1,\ \omega_n(R)\le b^n.
--   $$
--
--   Even when the requested decay factor is fixed in advance, no effectively enumerable system of certificates can be both sound and complete.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Corollary 7, lines 2096–2105 and 2127–2132.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.no_fixed_certificates (b : ℚ) (hb : 0 < b) (hb' : b < 1) :
    ¬ RecognizesBase (fun x => x ≤ (b : ℝ)) := by sorry

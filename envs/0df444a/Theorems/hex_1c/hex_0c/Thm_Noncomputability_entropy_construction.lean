-- Prove2me | Theorems.hex_1c.hex_0c.Thm_Noncomputability_entropy_construction
-- name    : Noncomputability.entropy_construction
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:07:35.599782+00:00
-- url     : https://prove2.me/theorems/1c0c6431-4e82-5db2-b90b-4bf44649dc65
-- title:
--   A uniform entropy construction for finite permutation tests
-- statement:
--   Let $T_c$ be any computably described family of finite permutation tests indexed by program codes. Write $A_n(T_c)$ for the maximum acceptance probability on $n$ points.
--
--   There are channels $N_{c,k}$ with uniformly computable real rational Choi descriptions, baselines $U_{c,k}$ uniformly approximable within one bit, and scales $x_{c,k}\ge 1$ tending to infinity for each fixed $c$. Put
--
--   $$
--   B_{c,k,n}=U_{c,k}+2x_{c,k}^{9}\bigl(1-A_n(T_c)\bigr).
--   $$
--
--   1. At every stage $k$ and length $n\ge1$, some input has output entropy per use at most $B_{c,k,n}$.
--   2. For each $c$, at all sufficiently large stages, a single set of loss bounds applies to every length and every pure input on the whole block. In particular, for some constant $K_c$ independent of $k$ and $n$, the minimum output entropy per use satisfies
--
--   $$
--   B_{c,k,n}-K_c\le h_n(N_{c,k})\le B_{c,k,n}.
--   $$
--
--   The order of quantifiers permits taking the infimum over all lengths at a fixed stage. The upper bound holds even before the converse applies.
--
--   **Formalization Note** The lower estimate is packaged as bounds on excess entropy, type mismatches, cycle defects and missed fixed points. The construction proves a uniform lower estimate first and can then take all residual loss witnesses to be zero.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Sections III–VII, especially lines 556–566 and equations (17)–(21), lines 1719–1830.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.entropy_construction : EntropyConstruction := by sorry

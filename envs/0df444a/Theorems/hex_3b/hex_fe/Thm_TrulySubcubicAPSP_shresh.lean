-- Prove2me | Theorems.hex_3b.hex_fe.Thm_TrulySubcubicAPSP_shresh
-- name    : TrulySubcubicAPSP.shresh
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T08:21:39.022414+00:00
-- url     : https://prove2.me/theorems/3bfe8496-c5be-5d28-a486-270831a08c94
-- title:
--   APSP in $O(n^{2.99294792})$ word-RAM steps
-- statement:
--   For every fixed $\kappa\in\mathbb N$, there exist one finite deterministic word-RAM program $P$, one natural constant $b$, and one step-bound function $T$ that work for every input size $n$, including $n=0,1$, and for every word width $W\ge b(\operatorname{Nat.log2}(n)+1)$. All encoded input numbers have absolute value at most $n^\kappa$. The run must halt with the specified verdict and output within $T(n)$ steps.
--
--   For a directed $n$-vertex graph with integer weights and no negative-weight closed walk, accept and compute every exact shortest-path distance in
--   $$T(n)=O(n^{2.99294792}).$$
--   Each ordered vertex pair receives a flag and a distance. Reachable pairs have flag one and an attained minimum path weight; unreachable pairs have flag zero and an unconstrained distance slot. Negative edge weights and missing edges are permitted. Empty paths give diagonal distance zero. No assumptions about other algorithms appear in the theorem.
--
--   Establish this bound using the shared APSP and word-RAM definitions of the foundation mission.
-- source:
--   https://github.com/shreshth-s/thin-matrix-results/blob/8a21eaae81599913dba562727e03a9b48c36a5b9/outputs/exponent-improvement.tex, Corollary cor:aligned-cache-apsp, deterministic O(n^2.99294792) for integer all-edges Exact Triangle, min-plus product and APSP with polynomially bounded integer weights and no negative cycles; working derivation improving arXiv:2610.06783v1 and arXiv:2610.17420v1

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.shresh :
    TrulySubcubicAPSP.APSP.SolvedInTime 2.99294792 := by sorry

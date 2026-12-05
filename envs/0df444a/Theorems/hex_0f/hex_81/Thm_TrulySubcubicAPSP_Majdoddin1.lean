-- Prove2me | Theorems.hex_0f.hex_81.Thm_TrulySubcubicAPSP_Majdoddin1
-- name    : TrulySubcubicAPSP.Majdoddin1
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T01:26:26.796871+00:00
-- url     : https://prove2.me/theorems/0f8176bd-cfce-58cb-9e55-76f6bedb5714
-- title:
--   APSP in $O(n^{2.99451})$ word-RAM steps
-- statement:
--   For every fixed $\kappa\in\mathbb N$, there exist one finite deterministic word-RAM program $P$, one natural constant $b$, and one step-bound function $T$ that work for every input size $n$, including $n=0,1$, and for every word width $W\ge b(\operatorname{Nat.log2}(n)+1)$, on inputs whose encoded integers have absolute value at most $n^\kappa$. For a directed $n$-vertex graph with integer weights and no negative-weight closed walk, the run halts with the specified verdict and computes all exact shortest-path distances within $T(n)$ word-RAM steps, where $T(n)=O(n^{2.99451})$. Each ordered pair receives a flag and a distance: flag one requires an attained minimum path weight, flag zero requires no path, with the distance cell unconstrained. Negative edge weights and missing edges are permitted, empty paths give diagonal distance zero, and no assumptions about other algorithms appear in the theorem. This is the weak fixed-exponent corollary of Corollary 16.1(d) of arXiv:2610.17420v1, which proves APSP in $n^{2.99450+o(1)}$ time.
-- source:
--   https://arxiv.org/abs/2610.17420v1, Corollary D (Corollary 16.1(d)) and Table 1; fixed-exponent rounding of n^{2.99450+o(1)} at delta = 0.00001

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Majdoddin1 :
    TrulySubcubicAPSP.APSP.SolvedInTime 2.99451 := by sorry

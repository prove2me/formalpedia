-- Prove2me | Theorems.hex_0e.hex_85.Thm_ChoresWMMS_trivial_cases_exact
-- name    : ChoresWMMS.trivial_cases_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:47:36.399317+00:00
-- url     : https://prove2.me/theorems/0e85688d-261e-58d5-9ec3-18b03ef91247
-- title:
--   No chores or one agent: every allocation is WMMS
-- statement:
--   Instances with no chores, or with a single agent, admit exact WMMS allocations.
--
--   Let $I=(N,M,w,v)$ be a chore instance with positive weights $w_i>0$ and nonnegative additive costs. Then:
--
--   1. if $M=\emptyset$, every allocation is WMMS (that is, $1$-WMMS): $v_i(A_i)\le\mathrm{WMMS}_i$ for every agent $i$;
--   2. if $N$ consists of a single agent, the (unique) allocation giving her all chores is WMMS.
--
--   These are the degenerate cases dismissed in the preliminaries of Nguyen, Elbassioni and Rothe ("Empty chore sets and the one-agent case are likewise immediate"), which allows the upper-bound analysis to assume a nonempty chore set and at least two agents whenever ratios are used.
--
--   **Formalization Note** Allocations are maps $A:M\to N$; item 2 is stated for every allocation, since with one agent there is only one bundle, `univ`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 3 (Preliminaries), p. 4: 'Empty chore sets and the one-agent case are likewise immediate. We may therefore assume positive costs and a nonempty chore set whenever ratios are used.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem trivial_cases_exact {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) :
    (IsEmpty M → ∀ A : M → N, IsApproxWMMS I 1 A) ∧
    (Subsingleton N → ∀ A : M → N, IsApproxWMMS I 1 A) := by sorry

end ChoresWMMS

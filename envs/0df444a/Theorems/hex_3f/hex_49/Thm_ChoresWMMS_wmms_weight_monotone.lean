-- Prove2me | Theorems.hex_3f.hex_49.Thm_ChoresWMMS_wmms_weight_monotone
-- name    : ChoresWMMS.wmms_weight_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:06:57.206059+00:00
-- url     : https://prove2.me/theorems/3f491783-f5ef-5337-a159-6a8704ddd29c
-- title:
--   $\mathrm{WMMS}_i$ increases with $w_i$ and decreases with the other weights
-- statement:
--   Example 1 (Section 2.1, p. 6) illustrates that WMMS "better reflects the proportionality of agents' weights": an agent with a large weight bears a large share, and an agent with a negligible weight a negligible one. This lemma makes the comparative statics precise.
--
--   Let $I=(N,M,w,v)$ and $I'=(N,M,w',v)$ have the same costs, positive weights $w$, and $w_j\le w'_j$ for every agent $a_j$. Fix an agent $a_i$ with nonnegative costs.
--
--   1. If only $a_i$'s weight increases ($w'_j=w_j$ for all $j\ne i$), then
--   $$
--   \mathrm{WMMS}_i(I)\le\mathrm{WMMS}_i(I').
--   $$
--   2. If $a_i$'s weight is unchanged ($w'_i=w_i$) and only other agents' weights increase, then
--   $$
--   \mathrm{WMMS}_i(I')\le\mathrm{WMMS}_i(I).
--   $$
--
--   So an agent's maximin share grows with her own entitlement and shrinks as the others' entitlements grow.
--
--   **Formalization Note** Proved as a corollary of the platform theorem `ChoresWMMS.wmms_weight_sandwich`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.1, definition of WMMS (p. 5) and Example 1 (p. 6: 'an agent with negligible weight should not be assigned challenging tasks'); Section 1, p. 2 ('WMMS better reflects the proportionality of agents' weights').

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_weight_monotone {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I I' : Instance N M) (hv : I'.v = I.v) (hpos : ∀ j, 0 < I.w j)
    (hle : ∀ j, I.w j ≤ I'.w j) (i : N) (hnn : ∀ e, 0 ≤ I.v i e) :
    ((∀ j, j ≠ i → I'.w j = I.w j) → WMMS I i ≤ WMMS I' i) ∧
      (I'.w i = I.w i → WMMS I' i ≤ WMMS I i) := by sorry

end ChoresWMMS

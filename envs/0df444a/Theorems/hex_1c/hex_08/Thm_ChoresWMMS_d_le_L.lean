-- Prove2me | Theorems.hex_1c.hex_08.Thm_ChoresWMMS_d_le_L
-- name    : ChoresWMMS.d_le_L
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:55:41.2413+00:00
-- url     : https://prove2.me/theorems/1c084828-ec81-5d54-a187-db7c8cc77113
-- title:
--   Section 4: $d_r\le L_r$ (by Claim 1)
-- statement:
--   This is the inequality $d_i\le L_i$ stated after the definition of the delegates' life windows (Section 4, p. 10: "By Claim 1, $d_i\le L_i$").
--
--   Let $I$ be a canonical instance with groups $1,\dots,k$. Group $r$ has weight $w_r$, and
--   $$L_r=\frac{\sum_{j<r}W_j}{w_r}.$$
--   For an agent $a$, let $d$ be the largest index $h$ of an item with $v_a(e_h)>w_r$, or $0$ if there is none. Then for every $1\le r\le k$:
--
--   1. for every agent $a$, $d\le L_r$;
--   2. in particular, for any choice of delegates $a_r$, the index $d_r=\max\{h: v_{a_r}(e_h)>w_r\}$ satisfies
--   $$d_r\le L_r .$$
--
--   The life window $\Phi_r=[d_r+1,f_r]$ of the delegate therefore starts no later than item $L_r+1$.
--
--   **Formalization Note.** $d$ is `lastAbove I a (groupWeight I r)` and $d_r$ is `lastExpensive I del r`. The proof uses Claim 1 (`ChoresWMMS.claim_1`), which is already proved on the platform.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4, p. 10: 'let d_i = argmax_h {v_i(e_h) > w_i} ... By Claim 1, d_i <= L_i.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem d_le_L {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) :
    (∀ a : Fin n, (lastAbove I a (groupWeight I r) : ℝ) ≤ threshold I r) ∧
    ∀ del : ℕ → Fin n, (lastExpensive I del r : ℝ) ≤ threshold I r := by sorry

end ChoresWMMS

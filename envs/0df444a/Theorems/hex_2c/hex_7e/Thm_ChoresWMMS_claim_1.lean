-- Prove2me | Theorems.hex_2c.hex_7e.Thm_ChoresWMMS_claim_1
-- name    : ChoresWMMS.claim_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:16.308713+00:00
-- url     : https://prove2.me/theorems/2c7e812c-70f6-5373-adab-6e6903615d9c
-- title:
--   Claim 1 — items after index L_r cost at most w_r
-- statement:
--   In a canonical instance, for every agent $a$, item $e_h$ and group $r\in[k]$ with $h>L_r$, $v_a(e_h)\le w_r$.
--
--   Differences from the source:
--   - encoding: groups G_1..G_k of equal-weight agents, w_1 > ⋯ > w_k, n_i, W_i, L_r (1-based) → groupOf, groupWeight, groupSize, groupTotal and threshold computed from the distinct weights (1-based groups); item e_h is e : Fin m with h = e.val + 1; reason: same objects on canonical instances
-- source:
--   arXiv:2510.06581v2, Claim 1, p. 9 (proof in Appendix B.1, p. 30)

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

/-- Claim 1 (arXiv:2510.06581v2, p. 9): in a canonical instance, every item `e_h` with
`h > L_r` (`r ∈ [k]`) costs every agent at most `w_r`. -/
theorem claim_1 {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (e : Fin m) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I)
    (he : threshold I r < (e.val + 1 : ℕ)) :
    I.v a e ≤ groupWeight I r := by sorry

end ChoresWMMS

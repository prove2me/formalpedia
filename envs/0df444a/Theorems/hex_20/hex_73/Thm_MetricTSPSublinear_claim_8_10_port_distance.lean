-- Prove2me | Theorems.hex_20.hex_73.Thm_MetricTSPSublinear_claim_8_10_port_distance
-- name    : MetricTSPSublinear.claim_8_10_port_distance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:51:28.219701+00:00
-- url     : https://prove2.me/theorems/20734dd5-bb5e-4d4c-aab5-615e3d5c6bdf
-- title:
--   Claim 8.10: vertex-to-port constraint $d_t(v,p)\le d_C(q_v,p)$
-- statement:
--   The vertex-to-port distance estimate in the proof of **Claim 8.10** of Azarmehr–Behnezhad (undamaged regular cells, Lemma 8.8). Fix $v\in V_P$ and a port $p$; let $x$ be the attachment point of $v$, and let $a=q_x$ if $q_x$ lies in the image of $P$, otherwise its closest port. The paper shows $d_t(v,p)\le d_C(q_v,p)$, where $t$ is the final local tree, through the chain
--   $$d_{C^*}(a,p)\le r+d_C(q_v,p),\qquad d_t(a,p)\le\max\{0,d_{C^*}(a,p)-3r\}\le\max\{0,d_C(q_v,p)-2r\},$$
--   followed by a case split on whether $v$ is guarded.
--
--   **Setting.** Real numbers $r\ge0$ (the net radius) and
--   1. $d_q=d_C(q_v,p)\ge0$, the core distance from $q_v$ to the port;
--   2. $d_A=d_{C^*}(a,p)$, the aligned-core distance before the guard segments are zeroed, with $d_A\le r+d_q$;
--   3. $d_t(a,p)$, which is $0$ if $a$ lies in the guard segment of $p$, and otherwise at most $d_A-3r$, because the path from $a$ to $p$ contains the whole guard segment, which retains weight at least $3r$ (undamagedness);
--   4. $d_t(v,a)$, which is $0$ if $v$ is guarded (its path to $x$ was zeroed), and otherwise at most $r$ (height bound), in which case $d_q>6r$;
--   5. the triangle inequality $d_t(v,p)\le d_t(v,a)+d_t(a,p)$.
--
--   **Claim.**
--   $$d_t(a,p)\le\max\{0,d_A-3r\},\qquad d_t(a,p)\le\max\{0,d_q-2r\},\qquad d_t(v,p)\le d_q .$$
--
--   This is the vertex-to-port constraint of (9), which together with metric domination makes the constructed tree a feasible local solution.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.2, proof of Claim 8.10 (pp.28-29)

import Mathlib

namespace MetricTSPSublinear

theorem claim_8_10_port_distance (r dq dA dtap dtva dtvp : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ dq)
    (hA : dA ≤ r + dq)
    (hcut : dtap = 0 ∨ dtap ≤ dA - 3 * r)
    (htri : dtvp ≤ dtva + dtap)
    (hcase : dtva = 0 ∨ (dtva ≤ r ∧ 6 * r < dq)) :
    dtap ≤ max 0 (dA - 3 * r) ∧ dtap ≤ max 0 (dq - 2 * r) ∧ dtvp ≤ dq := by sorry

end MetricTSPSublinear

-- Prove2me | Theorems.hex_30.hex_37.Thm_MetricTSPSublinear_lemma_5_3_center_step
-- name    : MetricTSPSublinear.lemma_5_3_center_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:19:48.54098+00:00
-- url     : https://prove2.me/theorems/30379e6c-cfed-5cde-a624-edee0521bddf
-- title:
--   Lemma 5.3: centers of the feasible regions are non-expansive (final step)
-- statement:
--   The final step of the non-expansiveness argument in the proof of **Lemma 5.3** of Azarmehr–Behnezhad: "let $\rho_u$ and $\rho_v$ be the radii of $I_u$ and $I_v$ respectively, and assume $\rho_u\ge\rho_v$. Take $x$ and $y$ to be the endpoints of a diameter in $I_u$. Their midpoint is $q_u$. One of these endpoints, say $x$, is in the direction away from $q_v$, meaning: $d_C(x,q_v)=d_C(x,q_u)+d_C(q_u,q_v)=\rho_u+d_C(q_u,q_v)$. Take the point $y\in I_v$ that is closest to $x$. Then, by the triangle inequality, it holds that:
--   $$d_C(x,y)\ge d_C(x,q_v)-d_C(y,q_v)\ge\rho_u+d_C(q_u,q_v)-\rho_v\ge d_C(q_u,q_v)."$$
--   Earlier in the proof it is shown that every point of $I_u$ is within distance $h=d(u,v)$ of $I_v$, so $d_C(x,y)\le h$.
--
--   **Setting.** In a (pseudo)metric space (the continuous tree $\mathcal R(C)$ with distance $d_C$), let $x,y,q_u,q_v$ be points and $\rho_u,\rho_v,h$ reals with
--
--   1. $d_C(x,q_v)=\rho_u+d_C(q_u,q_v)$;
--   2. $d_C(y,q_v)\le\rho_v$, since $y\in I_v$ and $q_v$ is the center of $I_v$, of radius $\rho_v$;
--   3. $\rho_v\le\rho_u$;
--   4. $d_C(x,y)\le h$.
--
--   **Claim.** $d_C(q_u,q_v)\le d_C(x,y)$, and hence $d_C(q_u,q_v)\le h=d(u,v)$.
--
--   This is the non-expansive property $d_C(q_u,q_v)\le d(u,v)$ of the map $q$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 5.3, proof of Lemma 5.3, last paragraph (p.18)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_5_3_center_step {X : Type} [PseudoMetricSpace X] (x y qu qv : X) (ρu ρv h : ℝ)
    (hx : dist x qv = ρu + dist qu qv) (hy : dist y qv ≤ ρv) (hρ : ρv ≤ ρu)
    (hxy : dist x y ≤ h) :
    dist qu qv ≤ dist x y ∧ dist qu qv ≤ h := by sorry

end MetricTSPSublinear

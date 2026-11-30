-- Prove2me | Theorems.hex_46.hex_2f.Thm_FourBlockIP_Prop12_midpoint_violation
-- name    : FourBlockIP.Prop12.midpoint_violation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:09:54.657027+00:00
-- url     : https://prove2.me/theorems/462fb977-88c5-5d9c-8e9c-5e399829d851
-- title:
--   Proposition 12 of KLL: $h(t)=\min\{|2T+1-t|,|t|\}$ violates midpoint convexity at $T$ with step $M\le T$
-- statement:
--   Let $T\ge1$ and $1\le M\le T$ be integers, and let
--
--   $$h(t)=\min\{|2T+1-t|,\ |t|\}\qquad(t\in\mathbb Z).$$
--
--   Then $h(T)=T$, $h(T-M)=T-M$, $h(T+M)=T+1-M$, and consequently
--
--   $$h(T)>\tfrac12h(T-M)+\tfrac12h(T+M)=T+\tfrac12-M .$$
--
--   This is the final computation in the proof of Proposition 12 of Koutecký–Lassota–Ligthart. Together with the closed form of the value function $h$ of the counterexample, it shows that $h$ is not midpoint convex on $r^*+M\mathbb Z$ for $r^*=T$ and any period $M\le T$. Hence, without the dilation guaranteed by Lemma 5, the value function need not be periodically convex.
--
--   **Formalization Note** The strict inequality is stated without fractions as $h(T-M)+h(T+M)<2h(T)$ over $\mathbb Z$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 19, proof of Proposition 12: 'We can conclude that h(t) = min{|2T + 1 − t|, |t|}. Now, choosing r* = T shows that for any M ∈ [T] it holds that h(T) = T > T + 1/2 − M = 1/2 |T − M| + 1/2 |2T + 1 − (T + M)| = 1/2 h(T − M) + 1/2 h(T + M).'

import Mathlib

namespace FourBlockIP.Prop12

theorem midpoint_violation (T M : ℤ) (hM1 : 1 ≤ M) (hMT : M ≤ T) :
    let h : ℤ → ℤ := fun t => min |2 * T + 1 - t| |t|
    h T = T ∧ h (T - M) = T - M ∧ h (T + M) = T + 1 - M ∧
      h (T - M) + h (T + M) < 2 * h T := by sorry

end FourBlockIP.Prop12

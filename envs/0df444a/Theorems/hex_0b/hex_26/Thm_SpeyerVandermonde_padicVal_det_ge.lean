-- Prove2me | Theorems.hex_0b.hex_26.Thm_SpeyerVandermonde_padicVal_det_ge
-- name    : SpeyerVandermonde.padicVal_det_ge
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T02:08:19.692541+00:00
-- url     : https://prove2.me/theorems/0b262c08-abc4-5483-831a-f6e97583add5
-- title:
--   Speyer's Vandermonde valuation bound: $v_p(\det(j^i))\ge N(N-p)/(2p)$
-- statement:
--   Let $p$ be a prime and $N\ge 0$, and let $V_N=\big(j^{\,i}\big)_{0\le i,j<N}$ (with $0^0=1$). Then
--   $$
--   v_p\big(\det V_N\big)\;\ge\;\frac{N(N-p)}{2p},
--   $$
--   where $v_p$ is the $p$-adic valuation (`padicValInt`).
--
--   This is a corrected exact form of example (1) of **David Speyer** on the GRH Polymath Zulip ([link](https://rh-polymath.zulipchat.com/#narrow/channel/658554-Extensions-of-the-proof/topic/Formalizing.20Vandermonde-style.20arguments/near/643880535)), who wrote that $p$ divides the Vandermonde determinant at least $N^2/(2p)$ times; read literally that fails for small $N$ (see `SpeyerVandermonde.literal_N_sq_bound_fails`), and the main term agrees. Proof: $\det V_N=\prod_{k<N}k!$; Legendre gives $v_p(k!)\ge\lfloor k/p\rfloor$; and with $r=N\bmod p$,
--   $$
--   2p\sum_{k<N}\Big\lfloor \frac kp\Big\rfloor=N(N-p)+r(p-r)\;\ge\;N(N-p).
--   $$
--   The bound is attained for $p=5$, $N=10$, where $v_5(\det V_{10})=5$.
-- source:
--   David Speyer, GRH Polymath Zulip, channel 'Extensions of the proof', topic 'Formalizing Vandermonde-style arguments', message 643880535, example (1), Dec 2026. https://rh-polymath.zulipchat.com/#narrow/channel/658554-Extensions-of-the-proof/topic/Formalizing.20Vandermonde-style.20arguments/near/643880535

import Mathlib

theorem SpeyerVandermonde.padicVal_det_ge (p : ℕ) [hp : Fact p.Prime] (N : ℕ) :
    ((N : ℚ) * N - N * p) / (2 * p) ≤
      (padicValInt p (Matrix.of fun i j : Fin N => ((j : ℤ) ^ (i : ℕ))).det : ℚ) := by sorry

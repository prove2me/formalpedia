-- Prove2me | Theorems.hex_35.hex_02.Thm_ChoresWMMS_degenerate_scale_case
-- name    : ChoresWMMS.degenerate_scale_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:31:57.050951+00:00
-- url     : https://prove2.me/theorems/35022dec-307b-59f2-8d13-fe2cd514bec4
-- title:
--   Case $\omega(u)=0$ of inequality (13) (Lemma 4.7)
-- statement:
--   The degenerate case $\omega(u)=0$ of the pointwise inequality (13) (proof of Lemma 4.7).
--
--   Let $M$ be a finite set of chores with nonnegative prices $p_h\ge0$, and write $E(z)=\sum_h(p_h-z)^+$, $D(z)=|\{h:p_h>z\}|$ and $P=\sum_hp_h$. Let $s,t,\rho$ be reals and let $\omega_t,\omega_u$ satisfy $0\le\omega_t\le\omega_u$ and $\omega_u=0$ (in the source $\omega_t=\omega(t)$ and $\omega_u=\omega(u)$ with $u=st$). Then:
--
--   1. $\omega_t=0$;
--   2. $F_s(t)=E(st\,\omega_t)=P$;
--   3. $F_\rho(st)=E(\rho\,st\,\omega_u)=P$;
--   4. the left side of (13) vanishes:
--   $$
--   F_s(t)-F_\rho(st)+N_s(t)=E(st\,\omega_t)-E(\rho\,st\,\omega_u)+st\,\omega_t\,D(st\,\omega_t)=0 .
--   $$
--
--   In the proof of Lemma 4.7, this is the case in which Lemma 4.6 is not available (it requires $\omega(u)>0$). Inequality (13) still holds because its right side $stR(t)$ is nonnegative.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.7, p. 9: 'Put u = st. If ω(u) = 0, both relevant profiles are zero and the left side is zero. Otherwise use Theorem 4.6 at u.' Profiles defined in (11), p. 8; E, D in Definition 4.4.

import Mathlib

namespace ChoresWMMS

open Finset

theorem degenerate_scale_case {H : Type} [Fintype H] (p : H → ℝ) (hp : ∀ h, 0 ≤ p h)
    (s t ρ ωt ωu : ℝ) (hωt0 : 0 ≤ ωt) (hmono : ωt ≤ ωu) (hωu : ωu = 0) :
    ωt = 0 ∧
    (∑ h, max (p h - s * t * ωt) 0) = ∑ h, p h ∧
    (∑ h, max (p h - ρ * (s * t) * ωu) 0) = ∑ h, p h ∧
    (∑ h, max (p h - s * t * ωt) 0) - (∑ h, max (p h - ρ * (s * t) * ωu) 0) +
      s * t * ωt * ((univ.filter (fun h => s * t * ωt < p h)).card : ℝ) = 0 := by sorry

end ChoresWMMS

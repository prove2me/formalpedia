-- Prove2me | Theorems.hex_08.hex_e4.Thm_ExactKMeans_ProductReduction_key_core_estimate
-- name    : ExactKMeans.ProductReduction.key_core_estimate
-- status  : Proved
-- author  : @milia
-- created : 2026-11-29T10:34:02.040288+00:00
-- url     : https://prove2.me/theorems/08e4be9a-140d-50e0-9140-b71d974e15a1
-- title:
--   Real core estimate for the distinct-selector key system (Lemma 17)
-- statement:
--   This is the scalar core of the distinct-selector case ($i'<i''$) of Lemma 17. After projecting the key equations onto the two local mean directions and the axis, three unknowns remain: the projections $q_1,q_2$ and the axial offset $\omega$. This lemma bounds them by the right-hand sides.
--
--   Let $s_b,\varepsilon,\kappa,r,\Delta,T,c_\beta,c_1,c_2,s_1,s_2,q_1,q_2,\omega,U_1,U_2,M,G,H$ and $\delta_1,\delta_2$ be real numbers. Assume:
--
--   1. $s_b\ge1$, $\Delta\ge1$, $T\ge0$, $0\le c_\beta\le1$, $r\ge0$ and $r\,s_b\le\frac{101}{100}$;
--   2. $0\le\varepsilon\le\kappa\le10^{-4}$, $|s_k|\le\varepsilon$ and $1-\frac{\varepsilon^2}2\le c_k\le1$ for $k=1,2$;
--   3. $G,H\ge0$, $\varepsilon G\le\kappa$, $rH\varepsilon G\le\kappa$ and $rH\varepsilon^2\le\kappa$;
--   4. with $W=2(|q_1|+|q_2|+|\omega|)+T$: $|U_1|,|U_2|\le GW$ and $|M|\le 2H\,|q_1-q_2-c_\beta T|$;
--   5. the three equations
--   $$
--   c_1s_bq_1-s_1U_1=\delta_1,\qquad c_2s_bq_2-s_2U_2=\delta_2-s_bc_\beta T,
--   $$
--   $$
--   4\Delta\,\omega=-r\Big(M+\frac{(c_1-1)U_1+s_1s_bq_1+(c_2-1)U_2+s_2s_bq_2}{s_b}\Big).
--   $$
--
--   Then, with $D=|\delta_1|+|\delta_2|$:
--
--   1. $|q_1|+|q_2|+|\omega|\le 3T+(4+2rH)\,D$;
--   2. $|\omega|\le \dfrac{rH(1+\varepsilon^2)D}{2\Delta s_b}+3\kappa W$;
--   3. $|q_1|\le 2(|\delta_1|+\kappa W)$;
--   4. $|q_2|\le T(1+\varepsilon^2)+2(|\delta_2|+\kappa W)$;
--   5. $|q_1-q_2-c_\beta T|\le \dfrac{(1+\varepsilon^2)\big(D+2\varepsilon GW\big)}{s_b}+T\varepsilon^2$.
--
--   In the application, $c_k,s_k$ are $\cos\varphi,\sin\varphi$ of the two state angles, $U_k$ are the local-frame components along $E_{ij}$, $M$ is the mean-direction coupling and $H=1/(\sin\psi\sin\beta)$ with $\psi=\theta_{i''}-\theta_{i'}$. The lemma isolates all the real inequalities of the case, so that the geometric part only has to verify its hypotheses.
-- source:
--   Bai, Fomin, Xu (2026), Exact Euclidean k-Means: Faster in the Plane, Hard Beyond It, held STOC 2027 submission; SHA-256 89f18334320ba73627305c6f8870ae70fef423ca012f8b71a3052e407c7e62ec, Lemma 17, printed p. 38 (PDF 39): quantitative core of the case $i'<i''$

import Definitions.hex_9c.hex_ab.Def_ExactKMeans_ProductReduction_Selector

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace ExactKMeans.ProductReduction

theorem key_core_estimate (sb ε κ r Δ T cβ c₁ c₂ s₁ s₂ q₁ q₂ ω U₁ U₂ M G Hs δ₁ δ₂ : ℝ)
    (hsb : 1 ≤ sb) (hΔ : 1 ≤ Δ) (hT : 0 ≤ T) (hcβ0 : 0 ≤ cβ) (hcβ1 : cβ ≤ 1)
    (hr0 : 0 ≤ r) (hr : r * sb ≤ 101 / 100) (hε0 : 0 ≤ ε) (hεκ : ε ≤ κ) (hκ : κ ≤ 1 / 10 ^ 4)
    (hs₁ : |s₁| ≤ ε) (hs₂ : |s₂| ≤ ε) (hc₁ : 1 - ε ^ 2 / 2 ≤ c₁) (hc₂ : 1 - ε ^ 2 / 2 ≤ c₂)
    (hc₁' : c₁ ≤ 1) (hc₂' : c₂ ≤ 1) (hG : 0 ≤ G) (hHs : 0 ≤ Hs)
    (hk1 : ε * G ≤ κ) (hk2 : r * Hs * (ε * G) ≤ κ) (hk3 : r * Hs * ε ^ 2 ≤ κ)
    (hU₁ : |U₁| ≤ G * (2 * (|q₁| + |q₂| + |ω|) + T))
    (hU₂ : |U₂| ≤ G * (2 * (|q₁| + |q₂| + |ω|) + T))
    (hM : |M| ≤ 2 * Hs * |q₁ - q₂ - cβ * T|)
    (E1 : c₁ * sb * q₁ - s₁ * U₁ = δ₁)
    (E2 : c₂ * sb * q₂ - s₂ * U₂ = δ₂ - sb * cβ * T)
    (E4 : 4 * Δ * ω = -r * (M + ((c₁ - 1) * U₁ + s₁ * sb * q₁ + (c₂ - 1) * U₂ + s₂ * sb * q₂) / sb)) :
    |q₁| + |q₂| + |ω| ≤ 3 * T + (4 + 2 * (r * Hs)) * (|δ₁| + |δ₂|) ∧
    |ω| ≤ r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / (2 * Δ * sb) +
      3 * κ * (2 * (|q₁| + |q₂| + |ω|) + T) ∧
    |q₁| ≤ 2 * (|δ₁| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) ∧
    |q₂| ≤ T * (1 + ε ^ 2) + 2 * (|δ₂| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) ∧
    |q₁ - q₂ - cβ * T| ≤
      (1 + ε ^ 2) * (|δ₁| + |δ₂| + 2 * (ε * G * (2 * (|q₁| + |q₂| + |ω|) + T))) / sb + T * ε ^ 2 := by
  sorry

end ExactKMeans.ProductReduction

-- Prove2me | Theorems.hex_31.hex_3f.Thm_ExactKMeans_ProductReduction_key_gen_estimate
-- name    : ExactKMeans.ProductReduction.key_gen_estimate
-- status  : Proved
-- author  : @milia
-- created : 2026-11-29T10:34:16.773233+00:00
-- url     : https://prove2.me/theorems/313f4957-64c0-4267-b2a4-3fc46939c502
-- title:
--   Estimates for the generalized distinct-selector key system (Lemma 17)
-- statement:
--   Use the Section 5 normalization: $a,b\ge1$, $ab\ge2$, odd $t\ge3$, $N=abt$, $\delta=N^{-5}$, the angle $\alpha$ and radius $r$ of the construction, $\beta=\arcsin\frac1{4a^2\sqrt b}$ and $\theta_i=\arcsin\frac{i+1}{a^2}$. In $\mathbb R^{2b+1}$ with standard frame $e_j,e_j^\perp$ ($j<b$) and axis $\hat e$, selector $i$ has origin $O_i=4(i+1)\hat e$, local frame vectors $E_{ij},E^\perp_{ij}$ and mean direction $\bar E^\perp_i$ (Definition 4). For a state $s$ write $\varphi(s)=2\big(s-\tfrac{t-1}2\big)\alpha$ and $\rho_i(j,s)=-\sin\varphi(s)\,E_{ij}+\cos\varphi(s)\,E^\perp_{ij}$.
--
--   A candidate is a pair of vertices $(i',j',s')$, $(i'',j'',s'')$ with $(i',j')$ of smaller color rank than $(i'',j'')$; then $i'\le i''$. Put $\Delta=i''-i'$.
--
--   Let $i'<i''$. Write $W_i=\sum_{j<b}\big(\cos\varphi(S_{ij})E_{ij}+\sin\varphi(S_{ij})E^\perp_{ij}\big)$, where $S$ are the target states of the candidate (states $s'$ at $(i',j')$, $s''$ at $(i'',j'')$, and the middle state elsewhere). Let $y\in\mathbb R^{2b+1}$, $\delta_1,\delta_2\in\mathbb R$ and $T\ge0$ satisfy the generalized key system
--
--   $$
--   \langle y,\rho_{i'}(j',s')\rangle=\delta_1,\qquad \langle y-T\hat e,\rho_{i''}(j'',s'')\rangle=\delta_2-\sqrt b\cos\beta\,T,
--   $$
--   $$
--   \langle y,E^\perp_{i'j}\rangle=0\ (j\ne j'),\qquad \langle y-T\hat e,E^\perp_{i''j}\rangle=0\ (j\ne j''),
--   $$
--   $$
--   4\Delta\Big(\langle y,\hat e\rangle-\frac T2\Big)=-\frac r{\sqrt b}\Big(\langle y,W_{i'}\rangle+\langle y-T\hat e,W_{i''}\rangle\Big).
--   $$
--
--   Put $q_1=\langle y,\bar E^\perp_{i'}\rangle$, $q_2=\langle y-T\hat e,\bar E^\perp_{i''}\rangle$, $\omega=\langle y,\hat e\rangle-\frac T2$, $\sin\psi=\sin\theta_{i''}\cos\theta_{i'}-\cos\theta_{i''}\sin\theta_{i'}$, $H=\frac1{\sin\psi\sin\beta}$, $G=\frac H{\sqrt b}+\sqrt b\frac{a^2}{\Delta}$, $\varepsilon=(t-1)\alpha$ and $\kappa=\frac1{1000aN}$. Then:
--
--   1. the five conclusions of the real core estimate hold for these $q_1,q_2,\omega$ (with $s_b=\sqrt b$, $c_\beta=\cos\beta$, $W=2(|q_1|+|q_2|+|\omega|)+T$);
--   2. the smallness relations $\varepsilon\le\kappa\le10^{-4}$, $\varepsilon G\le\kappa$, $rH\varepsilon G\le\kappa$, $rH\varepsilon^2\le\kappa$, $H\varepsilon G\le\kappa$, $H\varepsilon^2\le\kappa$ and $a^4\varepsilon G\le\kappa$ hold.
--
--   The key equations of Lemma 17, shifted to $y=x-O_{i'}$, are the case $\delta_1=\pm\delta$, $\delta_2=-t\delta$, $T=4\Delta$. The case $\delta_1=\delta_2=T=0$ shows that the homogeneous system has only the zero solution.
-- source:
--   Bai, Fomin, Xu (2026), Exact Euclidean k-Means: Faster in the Plane, Hard Beyond It, held STOC 2027 submission; SHA-256 89f18334320ba73627305c6f8870ae70fef423ca012f8b71a3052e407c7e62ec, Lemma 17, printed p. 38 (PDF 39): estimates in the case $i'<i''$

import Definitions.hex_27.hex_eb.Def_ExactKMeans_ProductReduction_Placement

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace ExactKMeans.ProductReduction

theorem key_gen_estimate (p : Parameters) (v : Candidate p) (y : E p.d) (δ₁ δ₂ T : ℝ)
    (hlt : v.1.1.1.1 < v.1.2.1.1) (hT : 0 ≤ T)
    (g1 : inner ℝ y (rotp p.alpha (stateValue p v.1.1.2) (localE p v.1.1.1.1 v.1.1.1.2)
      (localEP p v.1.1.1.1 v.1.1.1.2)) = δ₁)
    (g2 : inner ℝ (y - T • axis p) (rotp p.alpha (stateValue p v.1.2.2) (localE p v.1.2.1.1 v.1.2.1.2)
      (localEP p v.1.2.1.1 v.1.2.1.2)) = δ₂ - Real.sqrt p.b * Real.cos p.beta * T)
    (g3 : ∀ j, j ≠ v.1.1.1.2 → inner ℝ y (localEP p v.1.1.1.1 j) = 0)
    (g4 : ∀ j, j ≠ v.1.2.1.2 → inner ℝ (y - T • axis p) (localEP p v.1.2.1.1 j) = 0)
    (g5 : 4 * ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val) * (inner ℝ y (axis p) - T / 2) =
      -(p.r / Real.sqrt p.b) *
        (inner ℝ y (∑ j, rot p.alpha (stateValue p (targetStates p v v.1.1.1.1 j))
            (localE p v.1.1.1.1 j) (localEP p v.1.1.1.1 j)) +
         inner ℝ (y - T • axis p) (∑ j, rot p.alpha (stateValue p (targetStates p v v.1.2.1.1 j))
            (localE p v.1.2.1.1 j) (localEP p v.1.2.1.1 j)))) :
    let Δ : ℝ := (v.1.2.1.1.val : ℝ) - v.1.1.1.1.val
    let sb : ℝ := Real.sqrt p.b
    let Hs : ℝ := 1 / ((Real.sin (p.theta v.1.2.1.1) * Real.cos (p.theta v.1.1.1.1) -
      Real.cos (p.theta v.1.2.1.1) * Real.sin (p.theta v.1.1.1.1)) * Real.sin p.beta)
    let G : ℝ := Hs / sb + sb * ((p.a : ℝ) ^ 2 / Δ)
    let ε : ℝ := ((p.t : ℝ) - 1) * p.alpha
    let κ : ℝ := 1 / (1000 * (p.a : ℝ) * p.N)
    let q₁ : ℝ := inner ℝ y (localBarP p v.1.1.1.1)
    let q₂ : ℝ := inner ℝ (y - T • axis p) (localBarP p v.1.2.1.1)
    let ω : ℝ := inner ℝ y (axis p) - T / 2
    (|q₁| + |q₂| + |ω| ≤ 3 * T + (4 + 2 * (p.r * Hs)) * (|δ₁| + |δ₂|) ∧
    |ω| ≤ p.r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / (2 * Δ * sb) +
      3 * κ * (2 * (|q₁| + |q₂| + |ω|) + T) ∧
    |q₁| ≤ 2 * (|δ₁| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) ∧
    |q₂| ≤ T * (1 + ε ^ 2) + 2 * (|δ₂| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) ∧
    |q₁ - q₂ - Real.cos p.beta * T| ≤
      (1 + ε ^ 2) * (|δ₁| + |δ₂| + 2 * (ε * G * (2 * (|q₁| + |q₂| + |ω|) + T))) / sb + T * ε ^ 2) ∧
    (ε ≤ κ ∧ κ ≤ 1 / 10 ^ 4 ∧ ε * G ≤ κ ∧ p.r * Hs * (ε * G) ≤ κ ∧ p.r * Hs * ε ^ 2 ≤ κ ∧
      Hs * (ε * G) ≤ κ ∧ Hs * ε ^ 2 ≤ κ ∧ (p.a : ℝ) ^ 4 * (ε * G) ≤ κ) := by
  sorry

end ExactKMeans.ProductReduction

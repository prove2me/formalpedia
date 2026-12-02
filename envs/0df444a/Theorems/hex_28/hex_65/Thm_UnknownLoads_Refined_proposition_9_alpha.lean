-- Prove2me | Theorems.hex_28.hex_65.Thm_UnknownLoads_Refined_proposition_9_alpha
-- name    : UnknownLoads.Refined.proposition_9_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:18:52.053558+00:00
-- url     : https://prove2.me/theorems/28655960-a562-586d-89df-a02a10d5d7a5
-- title:
--   Proposition 9 (with $\alpha_k<1-1/k$) — below the threshold $j$, limits obey the infinite-server ODE and $v(j+1)$ decays
-- statement:
--   Proposition 9 of the paper, with the control parameters of the subsequence required to satisfy $\alpha_k<1-1/k$ (which holds for all large $k$ under the standing assumption $n^{\gamma_0}(1-\alpha_n)\ge\kappa>0$ of Theorem 2).
--
--   Fix $\omega\in\Omega_T$ and an increasing sequence $\mathcal K$ of system indices with $\alpha_k<1-\frac1k$ for all $k\in\mathcal K$. Suppose that
--
--   1. $\{q_k(\omega):k\in\mathcal K\}$ converges to $q\in D_{\mathbb R^{\mathbb N}}[0,T]$ in $\varrho$;
--   2. there are $j\in\{i\Delta:i\ge1\}$ and $0\le t_0<t_1\le T$ with $\ell_k(\omega,t)\le j$ and $q_k(\omega,t,j)<1$ for all $t\in[t_0,t_1]$ and $k\in\mathcal K$;
--
--   and that $u(t_0)>0$. Then for all $i>j$ the coordinate $q(i)$ is differentiable on $(t_0,t_1)$ with
--
--   $$
--   \dot q(t,i)=-\mu i\,[q(t,i)-q(t,i+1)],\qquad t\in(t_0,t_1),
--   $$
--
--   and $\{v_k(\omega,j+1):k\in\mathcal K\}$ converges uniformly over $[0,T]$ to a function $v(j+1)$ with
--
--   $$
--   v(t,j+1)<u(t_0)e^{-\mu(t-t_0)}\qquad\text{for all }t\in[t_0,t_1].
--   $$
--
--   While the threshold stays at most $j$, no task joins a pool with $j$ or more tasks, so the tail beyond $j$ drains at least exponentially; this drives (6c) and the proof of (6a) in Theorem 2.
--
--   The extra hypothesis $\alpha_k<1-1/k$ is what makes Remark 2 hold: without it, a threshold decrease triggered when exactly one pool has fewer than $\ell_k$ tasks can leave every pool with at least $h_k$ tasks, after which the next arrival is dispatched uniformly at random, possibly to a pool with $j$ or more tasks. The paper's proof of Proposition 9 relies on Remark 2 (tasks are routed to pools with fewer than $h_k$ tasks), which is why this hypothesis is stated explicitly here.
--
--   **Formalization Note** "$\omega\in\Omega_T$" is the predicate $\mathrm{IsNicePath}(B_T,\omega)$ of Proposition 7; $\mathcal K$ is a strictly increasing $\varphi:\mathbb N\to\mathbb N$ with $\varphi(0)\ge1$; (1) is coordinatewise uniform convergence on $[0,T]$; differentiability is `HasDerivAt` at each interior point. The hypothesis $u(t_0)>0$ is the one of the platform's `proposition_9`.
-- source:
--   Goldsztajn, Borst & van Leeuwaarden, Learning and balancing unknown loads in large-scale systems, arXiv:2012.10142v3, pp. 28–30, Proposition 9; Remark 2, p. 11

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem proposition_9_alpha (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℕ → ℝ} (sys : System D Ω P α)
    (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hφ₀ : 1 ≤ φ 0)
    (hα : ∀ k, α (φ k) < 1 - 1 / (φ k : ℝ))
    (y : ℝ → ℕ → ℝ)
    (ha : ∀ i, TendstoUniformlyOn (fun k t => sys.q (φ k) ω t i) (fun t => y t i) atTop
      (Icc 0 D.T))
    (j : ℕ) (hj : ∃ i : ℕ, 1 ≤ i ∧ j = i * D.Δ) (t₀ t₁ : ℝ)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ D.T)
    (hb : ∀ t ∈ Icc t₀ t₁, ∀ k, sys.ℓ (φ k) ω t ≤ j ∧ sys.q (φ k) ω t j < 1)
    (hu : 0 < D.fluidU sys.q0 t₀) :
    (∀ i, j < i → ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s => y s i) (-(D.mu * i) * (y t i - y t (i + 1))) t) ∧
    ∃ v : ℝ → ℝ,
      TendstoUniformlyOn (fun k t => sys.tailMass (φ k) ω t (j + 1)) v atTop (Icc 0 D.T) ∧
      ∀ t ∈ Icc t₀ t₁, v t < D.fluidU sys.q0 t₀ * Real.exp (-D.mu * (t - t₀)) := by sorry

end UnknownLoads.Refined

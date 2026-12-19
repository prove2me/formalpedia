-- Prove2me | Theorems.hex_1f.hex_0f.Thm_AutobidInapprox_safe_update_window
-- name    : AutobidInapprox.safe_update_window
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:09:37.72583+00:00
-- url     : https://prove2.me/theorems/1f0fe4f7-6d83-5c61-a079-1d26499c57f2
-- title:
--   Safe update rules are responsive on every window (Item 3 of Definition 4.7)
-- statement:
--   This is the step of the proof of [Lemma 4.8](p2m:theorem/09a44dfb-fe51-5d8f-98c9-6a3b6495b41e) (Section A.3) that verifies Item 3 of Definition 4.7, the responsiveness condition (10).
--
--   Let $\psi:[0,\infty]\to\mathbb R$ satisfy the preconditions of Lemma 4.8 for multiplier bound $M$, safe multiplier $m_{\mathrm{safe}}$ and constant $c>0$:
--
--   1. $\psi$ is nondecreasing with values in $[1,M]$;
--   2. $\psi(s')=m_{\mathrm{safe}}$ for $s'<1$;
--   3. $\psi(1+s)\ge\min\{M,(1+cs)m_{\mathrm{safe}}\}$ for every $s>0$.
--
--   Let the multipliers follow the update rule $m^{(\tau+1)}=\psi(r^{(\tau)})$, where $r^{(\tau)}$ is the cumulative value-to-payment ratio. Fix $s>0$ and rounds $t_1<t_2$ with $r^{(\tau)}\ge1+s$ for every $\tau\in[t_1,t_2-1]$. Then
--
--   $$m^{(\tau)}\ \ge\ \min\{M,(1+cs)\,m_{\mathrm{safe}}\}\qquad\text{for every }\tau\in[t_1+1,t_2],$$
--
--   and consequently
--
--   $$\frac1{t_2-t_1}\sum_{\tau=t_1+1}^{t_2}m^{(\tau)}\ \ge\ \min\{M,(1+cs)\,m_{\mathrm{safe}}\}.$$
--
--   The step functions (11), polynomial updates (12) and exponential updates (13) are all of this form ([Claim A.1](p2m:theorem/dab5fcdd-4335-58b0-8f47-3ffbea702003)). So learning dynamics that use them raise their multipliers as soon as their RoS constraint is slack by a constant factor.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section A.3 (p. 33), proof of Lemma 4.8, second paragraph: 'Since m_i^(tau) = psi(r_i^(tau-1)), it follows that m_i^(tau) >= psi(1+s) for all tau in [t1+1, t2] since psi is nondecreasing ... and (10) follows'

import Mathlib
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules
noncomputable section
open Classical ENNReal

namespace AutobidInapprox
/-- **Item 3 of Definition 4.7 for safe update rules** (arXiv:2602.09110v1, proof of Lemma 4.8,
p. 33). Let `ψ` satisfy the preconditions of Lemma 4.8 (`IsSafeUpdate M m_safe c ψ`) and let the
multipliers follow `m^{(τ+1)} = ψ(r^{(τ)})`. If `r^{(τ)} ≥ 1 + s` for all `τ ∈ [t₁, t₂ - 1]`, with
`s > 0` and `t₁ < t₂`, then `m^{(τ)} ≥ min{M, (1 + cs) m_safe}` for all `τ ∈ [t₁ + 1, t₂]`, and so
the average of `m^{(τ)}` over `[t₁ + 1, t₂]` is at least `min{M, (1 + cs) m_safe}`, which is (10). -/
theorem safe_update_window (M ms c : ℝ) (ψ : ℝ≥0∞ → ℝ) (hψ : IsSafeUpdate M ms c ψ)
    (r : ℕ → ℝ≥0∞) (m : ℕ → ℝ) (s : ℝ) (hs : 0 < s) (t₁ t₂ : ℕ) (h12 : t₁ < t₂)
    (hupd : ∀ τ ∈ Finset.Icc t₁ (t₂ - 1), m (τ + 1) = ψ (r τ))
    (hr : ∀ τ ∈ Finset.Icc t₁ (t₂ - 1), ENNReal.ofReal (1 + s) ≤ r τ) :
    (∀ τ ∈ Finset.Icc (t₁ + 1) t₂, min M ((1 + c * s) * ms) ≤ m τ) ∧
      min M ((1 + c * s) * ms) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ := by
  sorry
end AutobidInapprox

-- Prove2me | Theorems.hex_01.hex_a5.Thm_SingularityLab_Scalar_budget_focusing_first_zero
-- name    : SingularityLab.Scalar.budget_focusing_first_zero
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-10T18:43:10.005781+00:00
-- url     : https://prove2.me/theorems/01a51fd5-865e-56aa-bf3a-51977ba4f9bf
-- title:
--   First zero and transverse derivative bound under a finite comparison budget
-- statement:
--   Let $W,W',W'',a:\mathbb R\to\mathbb R$ be real functions; the displayed $W'$ and $W''$ are genuine derivatives, and $W''$ is continuous. Let $a$ be continuous and nonnegative on $[0,T]$, with $W(0)=1$, $W'(0)=-\kappa$, and $W''(t)\le a(t)W(t)$ whenever $t\in[0,T]$ and $W(t)>0$. Write $A=\int_0^T a(s)\,ds$. Assume $A<\kappa$ and $1\le(\kappa-A)T$. Then there is $t_0\in(0,T]$ satisfying
--   $$W(t_0)=0,\qquad W(s)>0\ (0\le s<t_0),\qquad W'(t_0)\le-(\kappa-A)<0.$$
--   The theorem refines zero existence to a first zero with a transverse derivative bound. It is a scalar analytic statement, with no geodesic or global causal conclusion.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Scalar/BudgetFocusing.lean, SingularityLab.Scalar.budget_focusing_first_zero, lines 230–273. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Scalar/BudgetFocusing.lean#L230-L273. The exact Lean statement and proof are supplied to Prove2Me.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Scalar/BudgetFocusing.lean#L230-L273 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib


/-!
# SG-01: finite-interval budget focusing lemma (scalar layer)

Frozen contract (`notes/SG_00_01_CC.md` §2).  Let `W : ℝ → ℝ` be `C²`, with genuine derivatives
`W'`, `W''` supplied as `HasDerivAt` data and `W''` continuous, and let `a` be continuous and
nonnegative on `[0,T]`.  Assume

* `W 0 = 1`, `W' 0 = -κ`;
* `W'' t ≤ a t * W t` for every `t ∈ [0,T]` with `0 < W t`;
* `A := ∫₀ᵀ a < κ` and `1 ≤ (κ - A) * T`.

Then `W` vanishes somewhere in `(0,T]` (`budget_focusing`).

The proof does **not** assume that `W` is decreasing or bounded by `1`; this is established by a
bootstrap (`deriv_neg_of_pos`): on any `[0,τ] ⊆ [0,T]` where `W > 0`, the first time `t₁` at which
`W'` would lose its negative sign has `W ≤ 1` on `[0,t₁]`, hence `W'' ≤ a` there, and integrating
gives `W' t₁ ≤ -κ + A < 0`, a contradiction.

This is a statement about a single real function.  It is *not* a geodesic-incompleteness statement.
A geometric reading of a zero of `W` as a caustic of a congruence requires a bridge that is not yet
built (see `ThetaBridge`).
-/

namespace SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral

section Budget

variable {W W' W'' a : ℝ → ℝ} {T κ : ℝ}





















end Budget

section ContDiff

variable {W a : ℝ → ℝ} {T κ : ℝ}





end ContDiff

end SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral
variable {W W' W'' a : ℝ → ℝ} {T κ : ℝ}

theorem SingularityLab.Scalar.budget_focusing_first_zero
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    (hbudget : ∫ t in (0)..T, a t < κ) (hlen : 1 ≤ (κ - ∫ t in (0)..T, a t) * T) :
    ∃ t₀ ∈ Ioc 0 T, W t₀ = 0 ∧ (∀ s ∈ Ico 0 t₀, 0 < W s) ∧
      W' t₀ ≤ -(κ - ∫ s in (0)..T, a s) := by sorry

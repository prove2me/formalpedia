-- Prove2me | Theorems.hex_27.hex_3a.Thm_Helfgott_prop_13_1_2_book
-- name    : Helfgott.prop_13_1_2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T10:02:49.660246+00:00
-- url     : https://prove2.me/theorems/273a86b5-77ec-53bb-aa54-aec067f3cc9d
-- title:
--   Abstract integral bound from arc masses and envelopes
-- statement:
--   ## Abstract integral bound from $\ell^2$ arc masses and $\ell^\infty$ weights
--
--   `prop_13_1_2` of calr3/ternary-goldbach `MinorArcs/Prop1312.lean` (Helfgott Prop. 13.1.2):
--   under mass bounds $\int_{M(n+1)}u\le H(n)$ and the $\ell^\infty$ envelope $v\le g(n)$ off
--   $M(n)$,
--   $$\int_{M(r_0)^c}uv\le g(r_0)\bigl(H(r_0)-\int_{M(r_0)}u\bigr)
--   +\sum_{r_0<n\le r_1}g(n)(H(n)-H(n-1)).$$
--   It is the abstract integral engine behind `thm_13_2_1_repaired`: take $u=|S_{a_1}|^2$,
--   $v=|S_{\eta_*}|$, $M(n)=\mathfrak M_{8,n}$.
-- source:
--   calr3/ternary-goldbach MinorArcs/Prop1312.lean: prop_13_1_2.

import Mathlib
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem prop_13_1_2_book {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {u v : Ω → ℝ} (hu : Integrable u μ) (huv : Integrable (fun ω => u ω * v ω) μ)
    (hu0 : ∀ ω, 0 ≤ u ω) {M : ℕ → Set Ω} (hM : ∀ n, MeasurableSet (M n))
    (hmono : Monotone M)
    {g H : ℕ → ℝ} {r₀ r₁ : ℕ} (h01 : r₀ ≤ r₁)
    (hg : ∀ n, r₀ ≤ n → n < r₁ → g (n + 1) ≤ g n) (hg0 : 0 ≤ g r₁)
    (hv : ∀ n, r₀ ≤ n → n ≤ r₁ → ∀ ω ∉ M n, v ω ≤ g n)
    (hH : ∀ n, r₀ ≤ n → n < r₁ → ∫ ω in M (n + 1), u ω ∂μ ≤ H n)
    (hH1 : ∫ ω, u ω ∂μ ≤ H r₁) :
    ∫ ω in (M r₀)ᶜ, u ω * v ω ∂μ ≤
      g r₀ * (H r₀ - ∫ ω in M r₀, u ω ∂μ) +
        ∑ n ∈ Finset.Ioc r₀ r₁, g n * (H n - H (n - 1)) := by sorry

end Helfgott

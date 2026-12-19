-- Prove2me | Theorems.hex_0a.hex_d9.Thm_FiniteEnergyPlane_rescaled_chart_bounds_of_cylEndAt_bounds
-- name    : FiniteEnergyPlane.rescaled_chart_bounds_of_cylEndAt_bounds
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T19:46:04.705783+00:00
-- url     : https://prove2.me/theorems/0ad9f5f9-7adc-5187-9105-dbda5d124536
-- title:
--   Bounds of a chart pass from cylindrical coordinates to rescaled disk coordinates
-- statement:
--   Let $E$ be a real normed space, $\Phi:\mathbb{C}\times\mathbb{C}\to E$, $z_0\in\mathbb{C}$, $w:\mathbb{C}\to\mathbb{R}$, $S\in\mathbb{R}$ and $r>0$. Let $\mathrm{cyl}(s,t)=z_0+e^{-2\pi s}e^{-2\pi i t}$, $F(s,t,b)=\Phi(\mathrm{cyl}(s,t),b)$ and $N(s,t)=\|F(s,t,0)\|$. Assume:
--   - for every $n$ there is $C$ such that for all $s\ge S$, $t\in\mathbb{R}$ and $|b|<r$: $F(s,t,b)\neq0$, $F$ is smooth near $(s,t,b)$, $\|D^kF(s,t,b)\|\le C\,N(s,t)$ for $k\le n$, $N(s,t)\le C\|F(s,t,b)\|$, and $N(s,t)\|v\|\le C\|DF(s,t,b)v\|$ for all $v$;
--   - there are $\varepsilon_0>0$ and $K>0$ with $K^{-1}|z-z_0|\le w(z)\le K|z-z_0|$ whenever $0<|z-z_0|<\varepsilon_0$.
--
--   For $z\neq z_0$ put $\Phi_z(q_1,q_2)=\|\Phi(z,0)\|^{-1}\,\Phi\bigl(z+w(z)q_1,\;q_2\bigr)$. Then there is $\varepsilon>0$ and, for every $n$, a constant $C'$ such that for every $z$ with $0<|z-z_0|<\varepsilon$ and every $b$ with $|b|<r$: $\Phi_z$ is smooth near $(0,b)$, $\|D^k\Phi_z(0,b)\|\le C'$ for $k\le n$, $\|\Phi_z(0,b)\|\ge C'^{-1}$, and $\|v\|\le C'\|D\Phi_z(0,b)v\|$ for all $v\in\mathbb{C}^2$.
--
--   Role: transfers bounded geometry of a chart along a cylindrical end to the disk charts rescaled by a weight comparable to the distance to the puncture; used for the estimates near the punctures in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $\mathrm{cyl}(s,t)$ is `cylEndAt w₀ s t`; $F$ is `fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)`; $\Phi_z$ is `fun q : ℂ × ℂ => ‖Φ (z, 0)‖⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)`; "smooth near" is `ContDiffAt ℝ ∞`, $D^k$ is `iteratedFDeriv ℝ k`, $D$ is `fderiv ℝ` (max norms on products). The quantifier order is `∃ ε > 0, ∀ n, ∃ C', ∀ z, …`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15); cylindrical coordinates at the punctures

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- From cylindrical to rescaled disk coordinates at a point `w₀`. Let `Φ : ℂ × ℂ → E` be such that
`F (s, t, b) = Φ (cylEndAt w₀ s t, b)`, normalized by `N (s, t) = ‖F (s, t, 0)‖`, has bounded
derivatives and bounded inverse derivative for `s ≥ S`, `|b| < r`, and let `w` be comparable to
`‖z - w₀‖` near `w₀`. Then the charts `Φ_z (q) = ‖Φ (z, 0)‖⁻¹ • Φ (z + w(z) q.1, q.2)` have the same
bounds at `(0, b)`, `|b| < r`, uniformly for `z` near `w₀`. -/
theorem rescaled_chart_bounds_of_cylEndAt_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : ℂ × ℂ → E) (w : ℂ → ℝ) (w₀ : ℂ) (S r : ℝ) (hr : 0 < r)
    (hF : ∀ n : ℕ, ∃ C : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) r,
      Φ (cylEndAt w₀ s t, b) ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) ∧
      (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2))
        (s, t, b)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, 0)‖) ∧
      ‖Φ (cylEndAt w₀ s t, 0)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, b)‖ ∧
      ∀ v : ℝ × ℝ × ℂ, ‖Φ (cylEndAt w₀ s t, 0)‖ * ‖v‖ ≤
        C * ‖fderiv ℝ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) v‖)
    (ε₀ K : ℝ) (hε₀ : 0 < ε₀) (hK : 0 < K)
    (hw : ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε₀ →
      K⁻¹ * ‖z - w₀‖ ≤ w z ∧ w z ≤ K * ‖z - w₀‖) :
    ∃ ε > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε → ∀ b ∈ ball (0 : ℂ) r,
      ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖Φ (z, 0)‖⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b) ∧
      (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℂ × ℂ =>
        ‖Φ (z, 0)‖⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b)‖ ≤ C) ∧
      C⁻¹ ≤ ‖‖Φ (z, 0)‖⁻¹ • Φ (z, b)‖ ∧
      ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
        ‖Φ (z, 0)‖⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b) v‖ := by
  sorry

end FiniteEnergyPlane

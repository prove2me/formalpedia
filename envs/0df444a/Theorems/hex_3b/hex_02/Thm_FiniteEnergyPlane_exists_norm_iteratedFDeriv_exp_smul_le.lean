-- Prove2me | Theorems.hex_3b.hex_02.Thm_FiniteEnergyPlane_exists_norm_iteratedFDeriv_exp_smul_le
-- name    : FiniteEnergyPlane.exists_norm_iteratedFDeriv_exp_smul_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T10:22:14.967293+00:00
-- url     : https://prove2.me/theorems/3b0223ab-19aa-5a3a-813c-a4d819605b1e
-- title:
--   Derivatives of the radial exponential map over a star-shaped level
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level and $P(a,x)=e^{2a}x$ for $(a,x)\in\mathbb{R}\times\mathbb{R}^{2n+2}$. Then for every $i\in\mathbb{N}$ there is a constant $K$ such that
--   $$\|D^iP(a,x)\|\le K\,e^{2a}\qquad\text{for all }a\in\mathbb{R}\text{ and }x\in S.$$
--
--   Role: derivative bounds for the identification $\mathbb{R}\times S\to\mathbb{R}^{2n+2}\setminus\{0\}$, $(a,x)\mapsto e^{2a}x$, uniform in the $\mathbb{R}$-direction after scaling; used near the punctures in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $P$ is `fun p : ℝ × V n => Real.exp (2 * p.1) • p.2`, $S$ is `energySurface H` with `IsStrictlyStarShapedLevel H`, $D^i$ is `iteratedFDeriv ℝ i` (max norm on $\mathbb{R}\times\mathbb{R}^{2n+2}$).
-- source:
--   U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), Section 2.2; H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The map `(a, x) ↦ e^{2a} x` has `i`-th derivative of size `O(e^{2a})` at points with `x ∈ S`. -/
theorem exists_norm_iteratedFDeriv_exp_smul_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (i : ℕ) :
    ∃ K : ℝ, ∀ a : ℝ, ∀ x ∈ energySurface H,
      ‖iteratedFDeriv ℝ i (fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) (a, x)‖ ≤
        K * Real.exp (2 * a) := by
  sorry

end FiniteEnergyPlane

-- Prove2me | Theorems.hex_42.hex_3e.Thm_DbarRegularity_sobolevNorm_one_superposition_remainder_le
-- name    : DbarRegularity.sobolevNorm_one_superposition_remainder_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:50:02.577818+00:00
-- url     : https://prove2.me/theorems/423e5018-d501-56d9-b50b-0897823963c3
-- title:
--   W^{1,p} bound for the second-order remainder of a superposition operator on the unit disk
-- statement:
--   Let $X,Y$ be real normed spaces, $1\le p<\infty$, $\rho,M\in\mathbb{R}$, $D$ the open unit disk in $\mathbb{C}$ and $\Omega=D\times B_X(0,\rho)$; $\|\varphi\|_{W^{k,p}(D)}=\sum_{j\le k}\|D^j\varphi\|_{L^p(D)}$ denotes the Sobolev norm on the open unit disk $D$, computed with the Fréchet derivatives of $\varphi$. There is a constant $C$ with the following property. Let $f:\mathbb{C}\times X\to Y$ be $C^3$ on $\Omega$ with $\|D^mf\|\le M$ on $\Omega$ for $m\le3$, let $f_0$ be $C^2$ on $\Omega$, and let $\varepsilon$ be such that $\|D^m(f-f_0)\|\le\varepsilon$ on $\Omega$ for $m\le2$. Let $a,b:\mathbb{C}\to X$ be $C^1$ on $D$ with $\|a\|\le\alpha$ and $\|b\|\le\beta$ on $D$, where $\alpha+\beta<\rho$. Then
--   $$N(z)=f(z,a(z)+b(z))-f(z,a(z))-D_xf_0(z,0)\,b(z)$$
--   satisfies
--   $$\|N\|_{W^{1,p}(D)}\le C(\varepsilon+\alpha+\beta)\big(\beta+\|Db\|_{L^p(D)}\big)+C\beta\|Da\|_{L^p(D)}.$$
--   Here $D_xf_0(z,0)$ is the derivative of $x\mapsto f_0(z,x)$ at $0$.
--
--   Role: one of the inputs of `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates` (estimates for the Cauchy–Riemann operator of $\tilde J$ in a chart around an embedded holomorphic disk); it is the abstract form of the quadratic estimate for the remainder of the Cauchy–Riemann operator in the chart.
--
--   **Formalization Note**: $\Omega$ is `ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ`, $D^m$ is `iteratedFDeriv ℝ m` (the bounds are required at the points of $\Omega$), $D_xf_0(z,0)$ is `fderiv ℝ (fun x => f₀ (z, x)) 0`, and $Da$, $Db$ are `fun z => fderiv ℝ a z`, `fun z => fderiv ℝ b z`. The norm is `DbarRegularity.sobolevNorm 1 p (ball 0 1)` and the $L^p(D)$ norms are `eLpNorm · p (volume.restrict (ball 0 1))`, all in `ℝ≥0∞`; $\alpha,\beta\in[0,\infty]$ bound `ENNReal.ofReal ‖·‖`, $\alpha+\beta<\rho$ is `α + β < ENNReal.ofReal ρ`, and $\varepsilon$ enters as `ENNReal.ofReal ε`. The constant $C\in\mathbb{R}_{\ge0}$ depends only on $p$, $\rho$, $M$ (and the spaces), not on $f$, $f_0$, $\varepsilon$, $a$, $b$.
-- source:
--   Standard; cf. D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS 2012, Section 3.1 and Appendix B

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace DbarRegularity

open MeasureTheory Metric
open scoped ENNReal NNReal

/-- `W^{1,p}` bound for the second-order remainder of a superposition operator on the unit disk
`D = ball 0 1`. Let `1 ≤ p < ∞`, `ρ, M ∈ ℝ`, and let `Ω = D × B_X(0, ρ)`. There is `C` such that: if
`f` is `C³` on `Ω` with all derivatives of order `≤ 3` bounded by `M` on `Ω`, and `f₀` is `C²` on `Ω` with
the derivatives of `f - f₀` of order `≤ 2` bounded by `ε` on `Ω`, then for maps `a, b : ℂ → X` that are
`C¹` on `D`, with `‖a‖ ≤ α`, `‖b‖ ≤ β` on `D` and `α + β < ρ`, the map
`N z = f (z, a z + b z) - f (z, a z) - D_x f₀ (z, 0) (b z)` satisfies
`‖N‖_{W^{1,p}(D)} ≤ C (ε + α + β) (β + ‖Db‖_{L^p(D)}) + C β ‖Da‖_{L^p(D)}`. -/
theorem sobolevNorm_one_superposition_remainder_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hp' : p < ⊤) (ρ M : ℝ) :
    ∃ C : ℝ≥0, ∀ (f f₀ : ℂ × X → Y) (ε : ℝ),
      ContDiffOn ℝ 3 f (ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ) →
      ContDiffOn ℝ 2 f₀ (ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ) →
      (∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m f x‖ ≤ M) →
      (∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ, ∀ m ≤ 2,
        ‖iteratedFDeriv ℝ m (fun y => f y - f₀ y) x‖ ≤ ε) →
      ∀ (a b : ℂ → X) (α β : ℝ≥0∞), ContDiffOn ℝ 1 a (ball 0 1) → ContDiffOn ℝ 1 b (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖a z‖ ≤ α) →
        (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖b z‖ ≤ β) → α + β < ENNReal.ofReal ρ →
        sobolevNorm 1 p (ball 0 1)
            (fun z => f (z, a z + b z) - f (z, a z) - fderiv ℝ (fun x => f₀ (z, x)) 0 (b z)) ≤
          C * (ENNReal.ofReal ε + α + β) *
              (β + eLpNorm (fun z => fderiv ℝ b z) p (volume.restrict (ball 0 1))) +
            C * β * eLpNorm (fun z => fderiv ℝ a z) p (volume.restrict (ball 0 1)) := by
  sorry

end DbarRegularity

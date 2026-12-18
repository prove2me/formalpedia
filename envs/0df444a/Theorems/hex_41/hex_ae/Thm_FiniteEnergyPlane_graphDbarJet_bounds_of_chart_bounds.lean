-- Prove2me | Theorems.hex_41.hex_ae.Thm_FiniteEnergyPlane_graphDbarJet_bounds_of_chart_bounds
-- name    : FiniteEnergyPlane.graphDbarJet_bounds_of_chart_bounds
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T09:37:49.392489+00:00
-- url     : https://prove2.me/theorems/41ae2b48-0cf2-5098-816a-a1e42cdac688
-- title:
--   Uniform bounds for the graph Cauchy--Riemann jet over charts of bounded geometry
-- statement:
--   We use the pointwise jet `graphDbarJet` of the definition `FiniteEnergyPlane_GraphChart`: for a chart $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$, a field $\tilde J$ of endomorphisms of $\mathbb{R}^4$, a finite set $\Gamma\subset\mathbb{C}$ with weight $w_\Gamma(z)=\prod_{z_j\in\Gamma}|z-z_j|$, a point $z$, a value $b\in\mathbb{C}$, a real linear $P$ and a real bilinear $Q$, $j^\Gamma_{\Phi,\tilde J}(z,b,P,Q)=\bigl(w_\Gamma G,\;w_\Gamma\,(Dw_\Gamma\otimes G+w_\Gamma\,DG\circ(1,P,Q))\bigr)$, where $G=G_{\Phi,\tilde J}(z,b,P)$ is the fibre defect `graphDbarPoint` of the graph with value $b$ and derivative $P$ at $z$ and $DG$ its derivative (the weighted 1-jet of $w_\Gamma G$ along a section with value $b$, derivative $P$ and second derivative $Q$ at $z$). For $\Gamma=\emptyset$ the weight is $1$.
--
--   Let $\Lambda$ be a real normed space and $(p,y)\mapsto\tilde J_p(y)\in\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ smooth on $\Lambda\times(\mathbb{R}^4\setminus\{0\})$. Let $p_0\in\Lambda$, $r>0$ and $C\in\mathbb{R}$. Then there are $\delta>0$ and $M$ with the following property. Let $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ be any map such that for every $b$ with $|b|<r$: $\Phi$ is smooth near $(0,b)$, $\|D^k\Phi(0,b)\|\le C$ for $0\le k\le5$, $\|\Phi(0,b)\|\ge C^{-1}$, and $\|v\|\le C\,\|D\Phi(0,b)v\|$ for all $v\in\mathbb{C}^2$. Then for every $(p,(b,X),Y)$ within distance $\delta$ of $(p_0,(0,0),0)$ and every $m\le3$, the $m$-th derivative at $(p,(b,X),Y)$ of
--   $$(p,(b,X),Y)\mapsto j^{\emptyset}_{\Phi,\tilde J_p}(0,b,X,Y)$$
--   has norm at most $M$.
--
--   Role: uniform derivative bounds for the pointwise nonlinearity of graph Cauchy–Riemann operators over a family of charts with uniformly bounded geometry; used near the punctures in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: the jet is `graphDbarJet Φ (Jt w.1) ∅ 0 w.2.1.1 w.2.1.2 w.2.2` in the variable `w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)`, derivatives are `iteratedFDeriv ℝ m`, and the ball is `ball (p₀, 0, 0) δ` (max norm). Smoothness of $\tilde J$ is `ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0})`; "smooth near $(0,b)$" is `ContDiffAt ℝ ∞ Φ (0, b)`; $D^k\Phi$ is `iteratedFDeriv ℝ k Φ` and $D\Phi$ is `fderiv ℝ Φ`. $\delta$ and $M$ do not depend on $\Phi$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: uniform bounds for the unweighted
graph Cauchy–Riemann jet over charts of bounded geometry. Let `(p, y) ↦ Jt p y` be smooth on
`Λ × (V 1 \ {0})`. Given `p₀`, `r > 0` and `C`, there are `δ > 0` and `M` such that for every chart
`Φ` which, at the points `(0, b)` with `|b| < r`, is smooth, has derivatives of order at most `5`
bounded by `C`, satisfies `‖Φ (0, b)‖ ≥ C⁻¹` and `‖v‖ ≤ C ‖DΦ(0, b) v‖`, the derivatives of order
at most `3` of `(p, (b, X), Y) ↦ graphDbarJet Φ (Jt p) ∅ 0 b X Y` are bounded by `M` on the ball
of radius `δ` around `(p₀, 0, 0)`. -/
theorem graphDbarJet_bounds_of_chart_bounds {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (Jt : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0}))
    (p₀ : Λ) (r C : ℝ) (hr : 0 < r) :
    ∃ δ > 0, ∃ M : ℝ, ∀ Φ : ℂ × ℂ → V 1,
      (∀ b ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ Φ (0, b) ∧
        (∀ k ≤ 5, ‖iteratedFDeriv ℝ k Φ (0, b)‖ ≤ C) ∧ C⁻¹ ≤ ‖Φ (0, b)‖ ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Φ (0, b) v‖) →
      ∀ x ∈ ball ((p₀, 0, 0) : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)) δ, ∀ m ≤ 3,
        ‖iteratedFDeriv ℝ m (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jt w.1) ∅ 0 w.2.1.1 w.2.1.2 w.2.2) x‖ ≤ M := by
  sorry

end FiniteEnergyPlane

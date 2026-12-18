-- Prove2me | Theorems.hex_0e.hex_a8.Thm_FiniteEnergyPlane_exists_contDiffAt_graphDbarJet_eq_comp_twoJet
-- name    : FiniteEnergyPlane.exists_contDiffAt_graphDbarJet_eq_comp_twoJet
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T10:09:42.777295+00:00
-- url     : https://prove2.me/theorems/0ea88708-14ce-50b6-a0a3-24351b1b8f44
-- title:
--   The graph Cauchy--Riemann jet as a smooth function of the 2-jet of the chart
-- statement:
--   We use the pointwise jet `graphDbarJet` of the definition `FiniteEnergyPlane_GraphChart`: for a chart $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$, a field $\tilde J$ of endomorphisms of $\mathbb{R}^4$, a finite set $\Gamma\subset\mathbb{C}$ with weight $w_\Gamma(z)=\prod_{z_j\in\Gamma}|z-z_j|$, a point $z$, a value $b\in\mathbb{C}$, a real linear $P$ and a real bilinear $Q$, $j^\Gamma_{\Phi,\tilde J}(z,b,P,Q)=\bigl(w_\Gamma G,\;w_\Gamma\,(Dw_\Gamma\otimes G+w_\Gamma\,DG\circ(1,P,Q))\bigr)$, where $G=G_{\Phi,\tilde J}(z,b,P)$ is the fibre defect `graphDbarPoint` of the graph with value $b$ and derivative $P$ at $z$ and $DG$ its derivative (the weighted 1-jet of $w_\Gamma G$ along a section with value $b$, derivative $P$ and second derivative $Q$ at $z$). For $\Gamma=\emptyset$ the weight is $1$.
--
--   Let $\Lambda$ be a real normed space and $(p,y)\mapsto\tilde J_p(y)\in\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ smooth on $\Lambda\times(\mathbb{R}^4\setminus\{0\})$. Write $L^k$ for the real $k$-linear maps $\mathbb{C}^k\to\mathbb{C}$. Then there is a map
--   $$\mathcal G:\Lambda\times\mathbb{R}^4\times L(\mathbb{C}^2,\mathbb{R}^4)\times L(\mathbb{C}^2,L(\mathbb{C}^2,\mathbb{R}^4))\times L^1\times L^2\to\mathbb{C}\times L^1$$
--   which is $C^\infty$ near every point $(p,y,A,B,P,Q)$ with $y\neq0$ and $A$ bijective, such that for every chart $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$, every $(z,b)$ at which $\Phi$ is $C^2$ (on a neighbourhood) with $\Phi(z,b)\neq0$ and $D\Phi(z,b)$ bijective, and all $p,P,Q$,
--   $$j^{\emptyset}_{\Phi,\tilde J_p}(z,b,P,Q)=\mathcal G\bigl(p,\;\Phi(z,b),\;D\Phi(z,b),\;D^2\Phi(z,b),\;P,\;Q\bigr).$$
--
--   Role: the unweighted graph Cauchy–Riemann jet depends only, and smoothly, on the parameter, on the 2-jet of the chart at the point and on the jet of the section; used for estimates that are uniform over families of charts, e.g. in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: the jet is `graphDbarJet Φ (Jt p) ∅ z b P Q`; $D\Phi(z,b)$ is `fderiv ℝ Φ (z, b)` and $D^2\Phi(z,b)$ is `fderiv ℝ (fderiv ℝ Φ) (z, b)` (an element of `ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1`); $L^1$, $L^2$ are `ℂ [×1]→L[ℝ] ℂ`, `ℂ [×2]→L[ℝ] ℂ`; "$C^2$ near $(z,b)$" is `ContDiffAt ℝ 2 Φ (z, b)` and smoothness of $\mathcal G$ is `ContDiffAt ℝ ∞ G x` at every `x` with `x.2.1 ≠ 0` and `Function.Bijective x.2.2.1`. Smoothness of $\tilde J$ is `ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0})`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

/-- The unweighted graph Cauchy–Riemann jet depends smoothly on the parameter, the 2-jet of the chart
and the jet of the section: for a family `(p, y) ↦ Jt p y` smooth on `Λ × (V 1 \ {0})` there is one
map `G`, smooth near every point with `y ≠ 0` and `A` bijective, such that for every chart `Φ` that is
`C²` near `(z, b)` with `Φ (z, b) ≠ 0` and `DΦ(z, b)` bijective,
`graphDbarJet Φ (Jt p) ∅ z b P Q = G (p, Φ (z, b), DΦ(z, b), D²Φ(z, b), P, Q)`. -/
theorem exists_contDiffAt_graphDbarJet_eq_comp_twoJet {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (Jt : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0})) :
    ∃ G : Λ × V 1 × (ℂ × ℂ →L[ℝ] V 1) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1) ×
        (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ) → ℂ × (ℂ [×1]→L[ℝ] ℂ),
      (∀ x : Λ × V 1 × (ℂ × ℂ →L[ℝ] V 1) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1) ×
          (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ),
        x.2.1 ≠ 0 → Function.Bijective x.2.2.1 → ContDiffAt ℝ ∞ G x) ∧
      ∀ (Φ : ℂ × ℂ → V 1) (p : Λ) (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (Q : ℂ [×2]→L[ℝ] ℂ),
        ContDiffAt ℝ 2 Φ (z, b) → Φ (z, b) ≠ 0 → Function.Bijective (fderiv ℝ Φ (z, b)) →
        graphDbarJet Φ (Jt p) ∅ z b P Q =
          G (p, Φ (z, b), fderiv ℝ Φ (z, b), fderiv ℝ (fderiv ℝ Φ) (z, b), P, Q) := by
  sorry

end FiniteEnergyPlane

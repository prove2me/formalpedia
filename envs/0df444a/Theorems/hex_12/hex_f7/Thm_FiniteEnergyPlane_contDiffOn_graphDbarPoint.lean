-- Prove2me | Theorems.hex_12.hex_f7.Thm_FiniteEnergyPlane_contDiffOn_graphDbarPoint
-- name    : FiniteEnergyPlane.contDiffOn_graphDbarPoint
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:25:35.828227+00:00
-- url     : https://prove2.me/theorems/12f7f57d-73b7-50db-a181-7f08a7566578
-- title:
--   The fibre defect of graphs is smooth over a smooth local chart
-- statement:
--   Let $U\subset\mathbb{C}\times\mathbb{C}$ and $S\subset\mathbb{R}^4$ be open, $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ smooth on $U$ with $D\Phi(q)$ bijective for every $q\in U$ and $\Phi(U)\subset S$, and $\tilde J:\mathbb{R}^4\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ smooth on $S$. For $(z,b,P)$ with $P$ a real linear map $\mathbb{C}\to\mathbb{C}$ let $G_{\Phi,\tilde J}(z,b,P)=y_2-P\,y_1$, where $D=D\Phi(z,b)$ and $y=D^{-1}\tilde J(\Phi(z,b))\,D(1,P1)$ (the fibre defect `graphDbarPoint` of the definition `FiniteEnergyPlane_GraphChart`).
--
--   Then $G_{\Phi,\tilde J}$ is $C^\infty$ on $\{(z,b,P):(z,b)\in U\}$.
--
--   Role: smoothness of the section $H(\tilde J,v)$ of Hofer–Wysocki–Zehnder (1999), § 11, used for the graph Cauchy–Riemann map of `FiniteEnergyPlane.graphDbarOp_contDiffOn_puncturedDisk` (Theorem 1.15).
--
--   **Formalization Note** $P$ ranges over `ℂ [×1]→L[ℝ] ℂ`; $D^{-1}$ is `ContinuousLinearMap.inverse`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (section $H(\tilde J,v)$ of the graph)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

/-- **The fibre defect of graphs is smooth over a smooth local chart.** Let `U ⊆ ℂ × ℂ` and
`S ⊆ V 1` be open, `Φ` smooth on `U` with bijective derivative at every point of `U` and
`Φ (U) ⊆ S`, and `Jt` smooth on `S`. Then `graphDbarPoint Φ Jt` is smooth on the set of
`(z, b, P)` with `(z, b) ∈ U`. -/
theorem contDiffOn_graphDbarPoint (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (U : Set (ℂ × ℂ)) (hU : IsOpen U) (S : Set (V 1)) (hS : IsOpen S)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hbij : ∀ q ∈ U, Function.Bijective (fderiv ℝ Φ q))
    (hmaps : MapsTo Φ U S) (hJt : ContDiffOn ℝ ∞ Jt S) :
    ContDiffOn ℝ ∞ (graphDbarPoint Φ Jt) {q | (q.1, q.2.1) ∈ U} := by
  sorry

end FiniteEnergyPlane

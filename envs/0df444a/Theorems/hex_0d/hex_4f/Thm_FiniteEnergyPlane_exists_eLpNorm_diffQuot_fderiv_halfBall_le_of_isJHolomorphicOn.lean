-- Prove2me | Theorems.hex_0d.hex_4f.Thm_FiniteEnergyPlane_exists_eLpNorm_diffQuot_fderiv_halfBall_le_of_isJHolomorphicOn
-- name    : FiniteEnergyPlane.exists_eLpNorm_diffQuot_fderiv_halfBall_le_of_isJHolomorphicOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T15:47:04.058948+00:00
-- url     : https://prove2.me/theorems/0d4f15ae-d8db-5ac6-8b5c-64b975634674
-- title:
--   Uniform L^p bound for tangential difference quotients of the first derivatives of a pseudoholomorphic half-disk near a totally real boundary point, p > 2
-- statement:
--   Let $p>2$. Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, $J$ a smooth almost complex structure on $O$, and $L\subseteq E$ a linear subspace. For $\rho\in\mathbb R$ put
--   $$D^+_\rho=\{|z|<\rho,\ \operatorname{Im}z\ge0\},\qquad D^+_{\rho,0}=\{|z|<\rho,\ \operatorname{Im}z>0\}.$$
--   Let $u:D^+_\rho\to O$ be continuous on $D^+_\rho$, of class $C^\infty$ and $J$-holomorphic on $D^+_{\rho,0}$ (i.e. $\partial_su+J(u)\partial_tu=0$ there), with $Du\in L^p(D^+_{\rho,0})$. Suppose that for every real $z$ with $|z|<\rho$ one has $u(z)\in L$ and $E=L\oplus J(u(z))L$. Then for every real $x_0$ with $|x_0|<\rho$ there are $\delta>0$ and $C$ such that for every real $h$ with $0<|h|<\delta$
--   $$\Big\|\frac{\partial_su(\cdot+h)-\partial_su}{h}\Big\|_{L^p(B^+)}+\Big\|\frac{\partial_tu(\cdot+h)-\partial_tu}{h}\Big\|_{L^p(B^+)}\le C,\qquad B^+=\{z:\ |z-x_0|<\delta,\ \operatorname{Im}z>0\}.$$
--
--   Role: the tangential (parallel to the boundary) part of the local $W^{2,p}$ regularity of pseudoholomorphic half-disks at a totally real boundary point, as in `FiniteEnergyPlane.exists_eLpNorm_fderiv_fderiv_halfBall_lt_top_of_isJHolomorphicOn`.
--
--   **Formalization Note** $\partial_su(z)$ is `fderiv ℝ u z 1` and $\partial_tu(z)$ is `fderiv ℝ u z Complex.I`; the shift is `z + h` with `h : ℝ` coerced to `ℂ`, and the quotient is `h⁻¹ • (…)`. Norms are `eLpNorm … (ENNReal.ofReal p)` for Lebesgue measure restricted to `ball (x₀ : ℂ) δ ∩ {z | 0 < z.im}`, and $C$ enters as `ENNReal.ofReal C`. $E=L\oplus BL$ is `IsCompl L (L.map (B : E →ₗ[ℝ] E))`. The constants $\delta$ and $C$ do not depend on $h$.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, §4 (boundary regularity); D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- Uniform `L^p` bound for tangential difference quotients of the first derivatives near a
boundary point of a totally real boundary, `p > 2`. Let `J` be a smooth almost complex structure
on an open set `O` of a finite-dimensional real vector space `E`, and `L ⊆ E` a linear subspace.
For `ρ > 0` put `D⁺_ρ = {|z| < ρ, Im z ≥ 0}` and `D₀ = {|z| < ρ, Im z > 0}`. Let `u` be continuous
on `D⁺_ρ` with values in `O`, `C^∞` and `J`-holomorphic on `D₀`, with `u(z) ∈ L` and
`E = L ⊕ J(u(z)) L` for real `z ∈ D⁺_ρ`, and with `Du ∈ L^p(D₀)`. Then for every real `x₀` with
`|x₀| < ρ` there are `δ > 0` and `C` such that for every real `h` with `0 < |h| < δ` the
difference quotients `h⁻¹ (∂ₛu(z + h) - ∂ₛu(z))` and `h⁻¹ (∂ₜu(z + h) - ∂ₜu(z))` have
`L^p` norms with sum at most `C` on the upper half-ball `{|z - x₀| < δ, Im z > 0}`. -/
theorem exists_eLpNorm_diffQuot_fderiv_halfBall_le_of_isJHolomorphicOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (L : Submodule ℝ E) (ρ : ℝ) (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (x₀ : ℝ) (hx₀ : |x₀| < ρ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ h : ℝ, h ≠ 0 → |h| < δ →
      eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) 1 - fderiv ℝ u z 1)) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) +
        eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) Complex.I - fderiv ℝ u z Complex.I))
          (ENNReal.ofReal p) (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) ≤
        ENNReal.ofReal C := by
  sorry

end FiniteEnergyPlane

-- Prove2me | Theorems.hex_22.hex_86.Thm_FiniteEnergyPlane_eq_of_halfPlane_dlambdaEnergy_eq_zero
-- name    : FiniteEnergyPlane.eq_of_halfPlane_dlambdaEnergy_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T13:36:30.609987+00:00
-- url     : https://prove2.me/theorems/2286d993-e3c6-5001-b403-cff5e7b58b93
-- title:
--   A finite-energy pseudoholomorphic half-plane with boundary on the level set and vanishing dλ-energy is constant
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^{2n+2}\setminus\{0\}$.
--
--   Let $\mathbb{H}=\{\operatorname{Im}z>0\}$ and let $w:\overline{\mathbb{H}}\to\mathbb{R}^{2n+2}\setminus\{0\}$ be smooth, $\tilde J$-holomorphic on $\mathbb{H}$ with finite Hofer energy $E_{\mathbb{H}}(w)<\infty$, with $w(x)\in S$ for every real $x$, and with $|\nabla w|\le C$ on $\mathbb{H}$. If
--   $$\int_{\mathbb{H}} w^*d\lambda=0 ,$$
--   then $w$ is constant on $\overline{\mathbb{H}}$.
--
--   Here $|\nabla w(z)|=\|D(a\circ w)(z)\|+\|D(\operatorname{pr}\circ w)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: a Liouville-type rigidity statement for finite-energy half-planes with boundary values in $\{0\}\times S$.
--
--   **Formalization Note** Smoothness on $\overline{\mathbb{H}}$ is `ContDiffOn ℝ ∞ w {z | 0 ≤ z.im}`; $|\nabla w|$ is `gradNorm H w`; $w(x)\in S$ is `w x ∈ energySurface H`; the energies are `energy H {z | 0 < z.im} w` and `dlambdaEnergy H {z | 0 < z.im} w`.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32 (first part)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A finite-energy `J̃`-holomorphic half-plane with boundary on `{0} × S` and vanishing
`dλ`-energy is constant. Let `w` be smooth and nonvanishing on the closed upper half-plane,
`J̃`-holomorphic with finite Hofer energy on the open upper half-plane, with `w(x) ∈ S` for real
`x` and `|∇w|` bounded. If the `dλ`-energy of `w` on the open upper half-plane is `0`, then `w`
is constant on the closed upper half-plane. -/
theorem eq_of_halfPlane_dlambdaEnergy_eq_zero {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (w : ℂ → V n)
    (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im}) (hw₀ : ∀ z : ℂ, 0 ≤ z.im → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w)
    (hE : energy H {z | 0 < z.im} w < ⊤) (hS : ∀ x : ℝ, w x ∈ energySurface H) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ C)
    (hzero : dlambdaEnergy H {z | 0 < z.im} w = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → 0 ≤ z₂.im → w z₁ = w z₂ := by
  sorry

end FiniteEnergyPlane

-- Prove2me | Theorems.hex_40.hex_48.Thm_FiniteEnergyPlane_disk_riemannHilbert_sum_smul
-- name    : FiniteEnergyPlane.disk_riemannHilbert_sum_smul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T13:14:29.246728+00:00
-- url     : https://prove2.me/theorems/4048f024-8a00-4b99-869a-d8fdcd26ffe7
-- title:
--   Real-linear combinations of homogeneous solutions of the disk boundary value problem
-- statement:
--   Let $D$ be the closed unit disk, $A$ a map from $D$ to the real-linear endomorphisms of $\mathbb{C}$ and $\varphi:\mathbb{R}\to\mathbb{C}$. Call $w:D\to\mathbb{C}$ a homogeneous solution if $w$ is smooth on $D$ and
--   $$\partial_sw+i\,\partial_tw+A\,w=0\ \text{ in the interior},\qquad w(e^{2\pi it})\in\mathbb{R}\,\varphi(t)\ \text{ for all }t .$$
--   If $b_1,\dots,b_m$ are homogeneous solutions and $a_1,\dots,a_m\in\mathbb{R}$, then $\sum_i a_i b_i$ is a homogeneous solution.
--
--   Role: the homogeneous solutions of the linear Cauchy–Riemann problem with boundary values in a loop of real lines form a real vector space.
--
--   **Formalization Note** The index set is any `Fintype`; smoothness on $D$ is `ContDiffOn` on the closed ball, and $\partial_s,\partial_t$ are `ds`, `dt`.
-- source:
--   Elementary; the linear structure used in H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Real-linear combinations of smooth solutions of the homogeneous problem
`∂ₛw + i ∂ₜw + A w = 0` on the unit disk with boundary values `w(e^{2πit}) ∈ ℝ φ(t)`
are again such solutions. -/
theorem disk_riemannHilbert_sum_smul (A : ℂ → ℂ →L[ℝ] ℂ) (φ : ℝ → ℂ) {ι : Type*} [Fintype ι]
    (b : ι → ℂ → ℂ) (a : ι → ℝ)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds (b i) z + Complex.I * dt (b i) z + A z (b i z) = 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, b i (ccwLoop 1 t) = r • φ t) :
    ContDiffOn ℝ ∞ (fun z => ∑ i, a i • b i z) (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds (fun z => ∑ i, a i • b i z) z +
        Complex.I * dt (fun z => ∑ i, a i • b i z) z + A z (∑ i, a i • b i z) = 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, ∑ i, a i • b i (ccwLoop 1 t) = r • φ t := by
  sorry

end FiniteEnergyPlane

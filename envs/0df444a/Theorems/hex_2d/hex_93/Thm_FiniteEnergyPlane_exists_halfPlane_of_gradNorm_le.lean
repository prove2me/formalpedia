-- Prove2me | Theorems.hex_2d.hex_93.Thm_FiniteEnergyPlane_exists_halfPlane_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_halfPlane_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T13:36:49.225564+00:00
-- url     : https://prove2.me/theorems/2d93d9d2-2c4e-52fa-907f-2f67e325229e
-- title:
--   Half-plane limits of pseudoholomorphic half-disks with boundary on a surface transverse to the Reeb field
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero.
--
--   Let $R_k\to\infty$, and for each $k$ let $v_k$ be smooth and nonvanishing on the closed half-disk $\{\operatorname{Im}z\ge0,\ |z|<R_k\}$ and $\tilde J$-holomorphic on its interior, with
--   $$v_k(x)\in e(K)\ \ (x\in\mathbb{R},\ |x|<R_k),\qquad E(v_k)\le C,\qquad |\nabla v_k|\le 2 ,$$
--   and assume $|\nabla v_k(p_k)|\ge\tfrac12$ at interior points $p_k$ with $|p_k|\le D$. Then there are a subsequence $(v_{k_j})$ and a map $w$ on the closed upper half-plane $\overline{\mathbb{H}}$ such that $w$ is smooth and nonvanishing on $\overline{\mathbb{H}}$, $\tilde J$-holomorphic on $\mathbb{H}$ with $E_{\mathbb{H}}(w)\le C$, $w(\mathbb{R})\subseteq e(K)$, $|\nabla w|\le2$ on $\mathbb{H}$, $w$ is nonconstant on $\mathbb{H}$, and for every $r$
--   $$\int_{\mathbb{H}\cap B_r}w^*d\lambda\ \le\ \liminf_{j\to\infty}\int_{\mathbb{H}\cap B_r}v_{k_j}^*d\lambda .$$
--
--   Here $|\nabla v(z)|=\|D(a\circ v)(z)\|+\|D(\operatorname{pr}\circ v)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: the boundary counterpart of the compactness statement for sequences of finite-energy curves on growing discs.
--
--   **Formalization Note** $|\nabla v|$ is `gradNorm H v` (interior points only); $E$ is Hofer's energy `energy H {z | 0 < z.im ∧ ‖z‖ < R k} (v k)`; the hypothesis at $p_k$ is `1 ≤ 2 * gradNorm H (v k) (p k)` with `0 < (p k).im`.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Half-plane limits of `J̃`-holomorphic half-disks with boundary on `e(K)`. Let `e` embed the
disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with no zero of the characteristic
field of `e`. Let `R k → ∞` and let `v k` be smooth and nonvanishing on the closed half-disk
`{0 ≤ Im z, |z| < R k}`, `J̃`-holomorphic on its interior, with real boundary points mapped into
`e(K)`, energy at most `C`, and `|∇v k| ≤ 2`. Suppose `|∇v k (p k)| ≥ 1/2` at interior points
`p k` with `|p k| ≤ D`. Then a subsequence has a limit `w` on the closed upper half-plane: `w` is
smooth, nonvanishing, `J̃`-holomorphic with energy at most `C` on the open half-plane, maps real
points into `e(K)`, has `|∇w| ≤ 2`, is nonconstant, and its `dλ`-energy on each half-disk is at
most the `liminf` of those of the subsequence. -/
theorem exists_halfPlane_of_gradNorm_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (C : ℝ) (hC : ∀ k, energy H {z | 0 < z.im ∧ ‖z‖ < R k} (v k) ≤ ENNReal.ofReal C)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (D : ℝ) (p : ℕ → ℂ) (hp : ∀ k, 0 < (p k).im ∧ ‖p k‖ ≤ D)
    (hp1 : ∀ k, 1 ≤ 2 * gradNorm H (v k) (p k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1, ContDiffOn ℝ ∞ w {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w ∧
      energy H {z | 0 < z.im} w ≤ ENNReal.ofReal C ∧ (∀ x : ℝ, w x ∈ e '' K) ∧
      (∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ 2) ∧
      (∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂) ∧
      ∀ r : ℝ, dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} w ≤
        liminf (fun j => dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} (v (φ j))) atTop := by
  sorry

end FiniteEnergyPlane

-- Prove2me | Theorems.hex_24.hex_78.Thm_FiniteEnergyPlane_exists_halfPlane_limit_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_halfPlane_limit_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T21:14:19.694891+00:00
-- url     : https://prove2.me/theorems/24789ed6-3130-5ca1-93cf-604fdbdb4953
-- title:
--   Half-plane limits of pseudoholomorphic half-disks with uniform convergence on compact sets
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$.
--
--   Let $e:\mathbb{C}\to\mathbb{R}^4$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset\{|z|<\rho\}$ be compact and free of zeros of the characteristic field of $e$. Let $R_k\to\infty$ and let $v_k$ be smooth on the half-disks $\{\operatorname{Im}z\ge 0,\ |z|<R_k\}$, nonvanishing, $\tilde J$-holomorphic on $\{\operatorname{Im}z>0,\ |z|<R_k\}$, with
--   - $v_k(x)\in e(K)$ for real $|x|<R_k$;
--   - Hofer energy $E(v_k)\le C$ on the open half-disks;
--   - $|\nabla v_k|\le 2$ on the open half-disks;
--   - $|\nabla v_k(p_k)|\ge\delta>0$ for points $p_k$ with $\operatorname{Im}p_k>0$ and $|p_k|\le D$.
--
--   Then there are a subsequence $v_{\varphi(j)}$ and a map $w$ of the closed upper half-plane $\bar{\mathbb{H}}$ with
--   1. $w$ smooth and nonvanishing on $\bar{\mathbb{H}}$, $\tilde J$-holomorphic on $\mathbb{H}$, nonconstant on $\mathbb{H}$;
--   2. $w(x)\in e(K)$ for all real $x$, $E(w)\le C$, $|\nabla w|\le 2$ on $\mathbb{H}$;
--   3. for every $r$, the $d\lambda$-energy of $w$ on $\{\operatorname{Im}z>0, |z|<r\}$ is at most the $\liminf$ of that of $v_{\varphi(j)}$;
--   4. $v_{\varphi(j)}\to w$ uniformly on every compact subset of $\bar{\mathbb{H}}$.
--
--   Role: the bubbling-off limit at the boundary, with the convergence statement needed to transport boundary information from the approximating disks to the limit.
--
--   **Formalization Note** $|\nabla v|$ is `gradNorm H v`, Hofer energy is `energy H`, $d\lambda$-energy is `dlambdaEnergy H`; the half-disks are `{z | 0 ≤ z.im ∧ ‖z‖ < R k}` (closed part) and `{z | 0 < z.im ∧ ‖z‖ < R k}` (open part), and conclusion 4 is `TendstoUniformlyOn (fun j => v (φ j)) w atTop Q` for every compact `Q ⊆ {z | 0 ≤ z.im}`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), proof of Theorem 2.1 (case of bounded boundary distance); H. Hofer, Invent. Math. 114 (1993), § 6

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Half-plane limits of pseudoholomorphic half-disks with boundary on a disk in `S`, with uniform
convergence. Let `e` embed a disk of radius `ρ > 1` into `S`, and `K ⊆ ball 0 ρ` compact without zeros of
the characteristic field. Let `v k` be smooth `J̃`-holomorphic maps on the half-disks
`{0 ≤ Im z, |z| < R k}` with `R k → ∞`, real boundary values in `e(K)`, Hofer energy at most `C`,
`|∇(v k)| ≤ 2`, and `|∇(v k)(p k)| ≥ δ > 0` at points `p k` of the open upper half-plane with `|p k| ≤ D`.
Then a subsequence converges uniformly on every compact subset of the closed upper half-plane to a
smooth nonconstant `J̃`-holomorphic map `w` of the closed upper half-plane with real boundary values in
`e(K)`, energy at most `C`, `|∇w| ≤ 2`, and `dλ`-energy on half-disks bounded by the `liminf`. -/
theorem exists_halfPlane_limit_of_gradNorm_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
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
    (δ : ℝ) (hδ : 0 < δ) (hp1 : ∀ k, δ ≤ gradNorm H (v k) (p k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1, ContDiffOn ℝ ∞ w {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w ∧
      energy H {z | 0 < z.im} w ≤ ENNReal.ofReal C ∧ (∀ x : ℝ, w x ∈ e '' K) ∧
      (∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ 2) ∧
      (∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂) ∧
      (∀ r : ℝ, dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} w ≤
        liminf (fun j => dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} (v (φ j))) atTop) ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q →
        TendstoUniformlyOn (fun j => v (φ j)) w atTop Q := by
  sorry

end FiniteEnergyPlane

-- Prove2me | Theorems.hex_0c.hex_43.Thm_FiniteEnergyPlane_exists_embeddedHoloDisk_of_isXiClose
-- name    : FiniteEnergyPlane.exists_embeddedHoloDisk_of_isXiClose
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T19:47:48.730339+00:00
-- url     : https://prove2.me/theorems/0c4335f6-50ab-595e-b715-5af8287425ab
-- title:
--   Embedded pseudoholomorphic disks with boundary near a nicely elliptic point persist under $C^k$-small changes of $J$
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and let $\tilde J$ denote the symplectization structure on $\mathbb{R}^4\setminus\{0\}\cong\mathbb{R}\times S$ determined by a compatible $J$ on $\xi$. Let $e$ be a smooth map embedding the open disk of radius $\rho>1$ into $S$, whose characteristic field vanishes on that disk exactly at one point $z_0$ of the open unit disk $\mathring D$, which is positive and nicely elliptic. Let $J_0$ be compatible and let $u_0$ be an embedded $\tilde J_0$-holomorphic disk on the closed unit disk $\bar D$ with boundary loop in $\{0\}\times e(\mathring D)$, of winding number $1$ around $e(z_0)$.
--
--   Then for every open set $W\subset\mathbb{R}^4$ containing $u_0(\bar D)$ there are an integer $k\ge 0$ and $\varepsilon>0$ such that for every compatible $J$ with
--   $$\|D^m(J-J_0)(x)\|\le\varepsilon\qquad(0\le m\le k,\ x\in S)$$
--   there is an embedded $\tilde J$-holomorphic disk $u$ with boundary loop in $\{0\}\times e(\mathring D)$, of winding number $1$ around $e(z_0)$, and $u(\bar D)\subset W$.
--
--   So the set of compatible structures admitting such a disk near $u_0$ is a $C^k$-neighbourhood of $J_0$; no condition on $e$ beyond the single nicely elliptic zero is needed.
--
--   **Formalization Note** The hypotheses on $e$ are `IsEmbeddedDisk H e ρ` and `HasNicelyEllipticPoint e z₀ ρ`; closeness is `IsXiClose H k ε J J₀`; disks are `IsEmbeddedHoloDisk` with boundary set `ball 0 1`, as in `FiniteEnergyPlane_SpanningDisk`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Let `e` embed the disk of radius `ρ > 1` into `S` with
exactly one characteristic zero `z₀` there, positive and nicely elliptic, and let `u₀` be an embedded
`J̃₀`-holomorphic disk with boundary loop in `e(D)`, winding once around `e z₀`. For every open set `W`
containing `u₀(D̄)` there are `k` and `ε > 0` such that for every compatible `J` that is `ε`-close to `J₀` in
`C^k` there is an embedded `J̃`-holomorphic disk with boundary loop in `e(D)`, winding once around `e z₀`,
which maps the closed unit disk into `W`. -/
theorem exists_embeddedHoloDisk_of_isXiClose (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (W : Set (V 1)) (hW : IsOpen W)
    (hu₀W : u₀ '' closedBall 0 1 ⊆ W) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ u : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u ∧ u '' closedBall 0 1 ⊆ W := by
  sorry

end FiniteEnergyPlane

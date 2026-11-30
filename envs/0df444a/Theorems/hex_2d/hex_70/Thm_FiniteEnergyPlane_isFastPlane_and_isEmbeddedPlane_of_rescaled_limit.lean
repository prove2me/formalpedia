-- Prove2me | Theorems.hex_2d.hex_70.Thm_FiniteEnergyPlane_isFastPlane_and_isEmbeddedPlane_of_rescaled_limit
-- name    : FiniteEnergyPlane.isFastPlane_and_isEmbeddedPlane_of_rescaled_limit
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T12:07:42.466277+00:00
-- url     : https://prove2.me/theorems/2d705109-26ff-49b4-a6de-e1b10703e390
-- title:
--   Rescaled limits at the end of a Bishop family are embedded fast planes
-- statement:
--   Let $S = H^{-1}(1) \subset \mathbb{R}^4$ be a strictly star-shaped level with contact form $\lambda$, let $J$ be a $d\lambda$-compatible complex structure on $\xi$, and let $\tilde J$ be the induced almost complex structure on the symplectization. Let $P$ be a prime periodic Reeb orbit with a special spanning disk $e$ (singular point $z_0$) whose positive $d\lambda_0$-area is less than $C$, and suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with Conley–Zehnder index at least $3$.
--
--   Let $u_n$ be embedded $\tilde J$-holomorphic disks without punctures whose boundary loops lie on $e$ and wind once around $e(z_0)$, whose projections to $S$ miss $P$ on the closed disk, which converge in $C^\infty_{loc}$ on $\overline{\mathbb{D}} \setminus \{0\}$ (derivatives within the closed disk) to the trivial cylinder over $P$, and such that for all large $n$ the $\xi$-component $\pi\, du_n$ vanishes nowhere in the open disk. Let $\varphi$ be strictly increasing, $z_n \to 0$, $\delta_n \to 0$ with $\delta_n > 0$, $c_n \in \mathbb{R}$, and $\Gamma \subset \mathbb{C}$ finite, and suppose that the rescaled maps $w \mapsto (c_n \cdot u_{\varphi(n)})(z_n + \delta_n w)$ converge in $C^\infty_{loc}(\mathbb{C} \setminus \Gamma)$ to a map $v$ which is a finite-energy $\tilde J$-holomorphic curve on $\mathbb{C} \setminus \Gamma$, has a nondegenerate positive end at $\infty$ asymptotic to $P$, has $\int v^* d\lambda > 0$, and has at each point of $\Gamma$ a nondegenerate negative end asymptotic to an orbit of period at most $C$.
--
--   Then $v$ is a fast finite-energy plane (in particular $v$ is a finite-energy plane on all of $\mathbb{C}$) and an embedding with injective derivative everywhere.
--
--   Role: this is the final step of the existence of an embedded fast plane from a special spanning disk (Hryniewicz–Salomão 2011, § 5.3; Hryniewicz 2014, Theorem 3.4). Together with the milestones on Bishop families, the limit of the family, the rescaled limit and the nonvanishing of $\pi\, du_n$, it yields the mission goal.
--
--   Formalization note: the hypotheses collect all the data available at the end of the Bishop family; `shiftA c` is the $\mathbb{R}$-translation in the symplectization and `IsFastPlane` asks for a finite-energy plane on `Set.univ` with prime asymptotic limit and `windπ = 0`.
-- source:
--   U. Hryniewicz, P. A. S. Salomão, On the existence of disk-like global sections for Reeb flows on the tight 3-sphere, Duke Math. J. 160 (2011), § 5.3 (Lemma 5.18 and Proposition 5.19); U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), proof of Theorem 3.4

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz–Salomão (2011), § 5.3 (the paragraphs after Lemma 5.18 and Proposition 5.19); Hryniewicz (2014),
proof of Theorem 3.4. Let `e` be a special spanning disk for the prime orbit `P` with area less than `C`, and suppose
every periodic orbit of period at most `C` is nondegenerate with Conley–Zehnder index at least `3`. Let `u_n` be
embedded `J̃`-holomorphic disks with boundary on `e` winding once around `e z₀`, whose projections miss the orbit,
which converge in `C^∞_loc` on the closed disk minus `0` to the trivial cylinder over `P`, and whose `ξ`-derivative
eventually vanishes nowhere in the open disk. Suppose `v` is a `C^∞_loc` limit on `ℂ \ Γ` of rescalings
`(c_n · u_{φ n})(z_n + δ_n w)` with `z_n → 0`, `δ_n → 0`, `δ_n > 0`, that `v` has finite energy, is asymptotic
to `P` at `∞`, has positive `dλ`-energy, and that its punctures in `Γ` are negative and asymptotic to orbits of
period at most `C`. Then `v` is an embedded fast finite-energy plane. -/
theorem isFastPlane_and_isEmbeddedPlane_of_rescaled_limit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n))
    (hdis : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x)
    (hconv : TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0})
    (hpi : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1, piDs H (u n) z ≠ 0)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (z : ℕ → ℂ) (δ c : ℕ → ℝ) (Γ : Finset ℂ) (v : ℂ → V 1)
    (hz : Tendsto z atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, 0 < δ n)
    (hv : JHolomorphic.TendstoCInftyLocOn (fun n w => shiftA (c n) (u (φ n)) (z n + δ n * w)) v
      (Γ : Set ℂ)ᶜ)
    (hvf : IsFiniteEnergyCurve H J (Γ : Set ℂ)ᶜ v) (hvP : IsNondegenerateEnd H v cylInf P 1)
    (hvE : 0 < dlambdaEnergy H (Γ : Set ℂ)ᶜ v)
    (hΓ : ∀ w ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt w) Q (-1)) :
    IsFastPlane H J v ∧ IsEmbeddedPlane v := by
  sorry

end FiniteEnergyPlane

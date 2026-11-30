-- Prove2me | Theorems.hex_11.hex_26.Thm_FiniteEnergyPlane_hasWindInfAt_one_of_tendstoCInftyLocOn_of_piDs_ne_zero
-- name    : FiniteEnergyPlane.hasWindInfAt_one_of_tendstoCInftyLocOn_of_piDs_ne_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T12:36:34.754973+00:00
-- url     : https://prove2.me/theorems/1126a9f1-e960-5956-b3bc-72b2be506ec5
-- title:
--   Asymptotic winding $1$ at $\infty$ for limits of maps with nonvanishing $\pi\,\partial_s$
-- statement:
--   Let $S = H^{-1}(1) \subset \mathbb{R}^4$ be a strictly star-shaped level, $J$ a $d\lambda$-compatible complex structure on $\xi$ and $\tilde J$ the induced almost complex structure on the symplectization. Let $\Gamma \subset \mathbb{C}$ be finite and let $w$ be a finite-energy $\tilde J$-holomorphic curve on $\mathbb{C} \setminus \Gamma$ with $\int w^* d\lambda > 0$, a nondegenerate positive puncture at $\infty$ asymptotic to a periodic orbit $P$, and nondegenerate negative punctures at the points of $\Gamma$. Let $r_n \to \infty$ and let $f_n$ be smooth maps on the balls $B(0, r_n)$ avoiding $0$ such that $f_n \to w$ in $C^\infty_{loc}(\mathbb{C} \setminus \Gamma)$ and, for all large $n$,
--   $$\pi\, \partial_s f_n(z) \neq 0 \qquad \text{for all } z \in B(0, r_n),$$
--   where $\pi\,\partial_s$ is the $\xi$-component of $\partial_s(\mathrm{proj} \circ f_n)$ in the global frame of $\xi$. Then the asymptotic winding of $w$ at $\infty$ in the global frame is
--   $$\mathrm{wind}_\infty(w, \infty) = 1.$$
--
--   Role: rescaled limits of disks or planes whose $\xi$-derivative never vanishes inherit winding $1$ at their positive puncture; this is the step that makes such limits fast planes (Hryniewicz–Salomão 2011, Lemma 5.18).
--
--   Formalization note: $\pi\,\partial_s$ is `piDs`, and the conclusion is `HasWindInfAt H w cylInf 1 1`.
-- source:
--   U. Hryniewicz, P. A. S. Salomão, On the existence of disk-like global sections for Reeb flows on the tight 3-sphere, Duke Math. J. 160 (2011), § 5.3 (Lemma 5.18); setting of U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012)

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `w` be a finite-energy `J̃`-holomorphic curve on `ℂ \ Γ` (`Γ` finite) with positive
`dλ`-energy, a nondegenerate positive puncture at `∞` and nondegenerate negative punctures at the
points of `Γ`. Let `f n` be smooth nonvanishing maps on the balls `B(0, r n)` with `r n → ∞`,
converging to `w` in `C^∞_loc(ℂ \ Γ)`, such that for all large `n` the `ξ`-component `π ∂ₛ(f n)`
(`piDs`) vanishes nowhere on `B(0, r n)`. Then `wind_∞(w, ∞) = 1` in the global frame. -/
theorem hasWindInfAt_one_of_tendstoCInftyLocOn_of_piDs_ne_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Γ : Finset ℂ) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w) (P : ReebOrbit H)
    (hinf : IsNondegenerateEnd H w cylInf P 1)
    (hΓ : ∀ z ∈ Γ, ∃ Pz : ReebOrbit H, IsNondegenerateEnd H w (cylEndAt z) Pz (-1))
    (hpos : dlambdaEnergy H (↑Γ)ᶜ w ≠ 0)
    (f : ℕ → ℂ → V 1) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (ball 0 (r n))) (hf0 : ∀ n, ∀ z ∈ ball (0 : ℂ) (r n), f n z ≠ 0)
    (hpi : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) (r n), piDs H (f n) z ≠ 0)
    (hconv : JHolomorphic.TendstoCInftyLocOn f w (↑Γ)ᶜ) :
    HasWindInfAt H w cylInf 1 1 := by
  sorry

end FiniteEnergyPlane

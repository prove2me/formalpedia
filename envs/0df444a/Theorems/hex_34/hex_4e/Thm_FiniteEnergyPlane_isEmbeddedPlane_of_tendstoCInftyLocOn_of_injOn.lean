-- Prove2me | Theorems.hex_34.hex_4e.Thm_FiniteEnergyPlane_isEmbeddedPlane_of_tendstoCInftyLocOn_of_injOn
-- name    : FiniteEnergyPlane.isEmbeddedPlane_of_tendstoCInftyLocOn_of_injOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T12:36:39.421215+00:00
-- url     : https://prove2.me/theorems/344ed9f0-43b1-5aa6-84ed-c11d2d84cbe6
-- title:
--   $C^\infty_{loc}$ limits of injective curves on exhausting balls are embedded fast planes
-- statement:
--   Let $S = H^{-1}(1) \subset \mathbb{R}^4$ be a strictly star-shaped level, $J$ a $d\lambda$-compatible complex structure on $\xi$ and $\tilde J$ the induced almost complex structure on the symplectization. Let $v$ be a fast finite-energy $\tilde J$-holomorphic plane. Let $r_n \to \infty$ and let $f_n$ be finite-energy $\tilde J$-holomorphic curves on the balls $B(0, r_n)$, each injective on $B(0, r_n)$, with
--   $$f_n \to v \quad \text{in } C^\infty_{loc}(\mathbb{C}).$$
--   Then $v$ is an embedding: it is injective and its derivative is injective at every point.
--
--   Role: embeddedness passes from injective approximating curves (for instance rescalings of embedded disks) to a fast plane in the limit; this extends the closedness of the set of embedded fast planes (Hryniewicz 2012, § 4.7) from sequences of planes to sequences of curves on exhausting balls.
--
--   Formalization note: the conclusion is `IsEmbeddedPlane v`.
-- source:
--   U. Hryniewicz, P. A. S. Salomão, On the existence of disk-like global sections for Reeb flows on the tight 3-sphere, Duke Math. J. 160 (2011), § 5.3 (proof of Proposition 5.19); cf. U. Hryniewicz, Trans. AMS 364 (2012), § 4.7

import Definitions.hex_7f.hex_5e.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `v` be a fast finite-energy plane, and let `f n` be finite-energy `J̃`-holomorphic curves on
the balls `B(0, r n)`, `r n → ∞`, each injective on its ball, converging to `v` in `C^∞_loc(ℂ)`.
Then `v` is embedded. -/
theorem isEmbeddedPlane_of_tendstoCInftyLocOn_of_injOn (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (v : ℂ → V 1) (hv : IsFastPlane H J v)
    (f : ℕ → ℂ → V 1) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (hf : ∀ n, IsFiniteEnergyCurve H J (ball 0 (r n)) (f n))
    (hinj : ∀ n, Set.InjOn (f n) (ball 0 (r n)))
    (hconv : JHolomorphic.TendstoCInftyLocOn f v Set.univ) :
    IsEmbeddedPlane v := by
  sorry

end FiniteEnergyPlane

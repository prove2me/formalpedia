-- Prove2me | Theorems.hex_45.hex_c0.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_jtilde_of_tendsto
-- name    : FiniteEnergyPlane.tendstoCInftyLocOn_jtilde_of_tendsto
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T22:55:04.72769+00:00
-- url     : https://prove2.me/theorems/45c07439-9c36-5dc0-a5e5-497354599d8d
-- title:
--   Symplectization structures of a smooth family converge in C-infinity-loc
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level, $\Lambda$ a real normed space and $J:\Lambda\times\mathbb{R}^{2n+2}\to\operatorname{End}(\mathbb{R}^{2n+2})$, $(p,x)\mapsto J_p(x)$, a smooth map such that $J_{p_0}$ is a $d\lambda_0$-compatible complex structure on $\xi$. Let $\tilde J_p$ be the associated almost complex structure on the symplectization $\mathbb{R}^{2n+2}\setminus\{0\}\cong\mathbb{R}\times S$. If $p_k\to p_0$, then $\tilde J_{p_k}\to\tilde J_{p_0}$ in $C^\infty_{loc}(\mathbb{R}^{2n+2}\setminus\{0\})$.
--
--   This supplies the convergence of almost complex structures needed to apply compactness results to $\tilde J_{p_k}$-holomorphic curves of a parametrized family.
--
--   **Formalization Note** $\tilde J_p$ is `Jtilde H (J p)`; convergence is `JHolomorphic.TendstoCInftyLocOn` on `{y | y ≠ 0}`. Only $J_{p_0}$ is assumed compatible; the other $J_p$ are arbitrary smooth fields of endomorphisms.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- `C^∞_loc` convergence of the symplectization structures of a smooth family. Let `S = H⁻¹(1)` be
strictly star-shaped and `J : Λ → (V n → End(V n))` jointly smooth, with `J p₀` a compatible complex
structure on `ξ`. If `p k → p₀`, then `J̃_{J (p k)} → J̃_{J p₀}` in `C^∞_loc` on `V n \ {0}`. -/
theorem tendstoCInftyLocOn_jtilde_of_tendsto {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V n → V n →L[ℝ] V n) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2))
    (p₀ : Λ) (hJ₀ : IsCompatibleXiStructure H (J p₀)) (p : ℕ → Λ)
    (hp : Tendsto p atTop (𝓝 p₀)) :
    JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde H (J (p k))) (Jtilde H (J p₀))
      {y : V n | y ≠ 0} := by
  sorry

end FiniteEnergyPlane

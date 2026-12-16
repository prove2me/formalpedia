-- Prove2me | Theorems.hex_37.hex_87.Thm_JHolomorphic_exists_bound_fderiv_of_tendstoLocallyUniformlyOn
-- name    : JHolomorphic.exists_bound_fderiv_of_tendstoLocallyUniformlyOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T22:55:04.546394+00:00
-- url     : https://prove2.me/theorems/3787c696-7158-5fa4-8dea-2c728c59c563
-- title:
--   Locally uniformly convergent pseudoholomorphic maps have locally bounded derivatives
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, and $J_\nu\to J$ in $C^\infty_{loc}(O)$ smooth almost complex structures on $O$. Let $U\subseteq\mathbb{C}$ be open and $u_\nu:U\to E$ maps of class $C^1$ which are $J_\nu$-holomorphic, $\partial_s u_\nu+J_\nu(u_\nu)\partial_t u_\nu=0$. Suppose $u_\nu\to v$ locally uniformly on $U$, where $v:U\to O$ is continuous. Then for every compact $K\subseteq U$ there is $M$ such that $\|Du_\nu(z)\|\le M$ for all $z\in K$ and all sufficiently large $\nu$.
--
--   No energy bound is assumed: $C^0_{loc}$ convergence to a continuous map into $O$ alone controls the first derivatives. This is the interior gradient bound used to upgrade $C^0$ closeness of pseudoholomorphic curves to $C^1$ closeness on compact sets.
--
--   **Formalization Note** $J$-holomorphicity is `JHolomorphic.IsJHolomorphicOn` and $C^\infty_{loc}$ convergence of the structures is `JHolomorphic.TendstoCInftyLocOn` on $O$. $E$ lives in `Type`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; C. Wendl, Lectures on Symplectic Field Theory, Prop. 9.1 and Section 9

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic maps gives locally uniform `C¹` bounds. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional
space `E`, `U ⊆ ℂ` open, and `u_ν` `C¹` maps that are `J_ν`-holomorphic on `U`. If `u_ν → v` locally
uniformly on `U`, where `v` is continuous with values in `O`, then on every compact `K ⊆ U` the
derivatives `Du_ν` are bounded uniformly for all large `ν`. -/
theorem exists_bound_fderiv_of_tendstoLocallyUniformlyOn {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O : Set E) (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O)
    (hconv : TendstoCInftyLocOn Jν J O) (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) U) (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν))
    (v : ℂ → E) (hv : ContinuousOn v U) (hvO : MapsTo v U O)
    (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ K, ‖fderiv ℝ (u ν) z‖ ≤ M := by
  sorry

end JHolomorphic

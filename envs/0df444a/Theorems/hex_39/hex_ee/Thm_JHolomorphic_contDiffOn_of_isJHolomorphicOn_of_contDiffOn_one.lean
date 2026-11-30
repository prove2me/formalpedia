-- Prove2me | Theorems.hex_39.hex_ee.Thm_JHolomorphic_contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one
-- name    : JHolomorphic.contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T15:10:27.785261+00:00
-- url     : https://prove2.me/theorems/39eee23b-8141-52ff-861e-db17d6d8e212
-- title:
--   C¹ pseudoholomorphic maps on open sets are smooth
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, $J$ a smooth almost complex structure on $O$, and $U\subseteq\mathbb C$ open. Let $u:U\to O$ be of class $C^1$ and $J$-holomorphic on $U$, i.e. $\partial_su+J(u)\partial_tu=0$ on $U$. Then $u$ is of class $C^\infty$ on $U$.
--
--   Role: interior smoothness of pseudoholomorphic maps, for maps that are already known to be $C^1$.
--
--   **Formalization Note** $C^1$ and $C^\infty$ on $U$ are `ContDiffOn ℝ 1 u U` and `ContDiffOn ℝ ∞ u U`; $J$-holomorphy is `JHolomorphic.IsJHolomorphicOn J U u`; the values lie in $O$ via `Set.MapsTo u U O`.
-- source:
--   C. Wendl, Lectures on Symplectic Field Theory, arXiv:1612.01009, Theorem 2.22; D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open scoped ContDiff

/-- Smoothness of `C¹` pseudoholomorphic maps. Let `J` be a smooth almost complex structure on an
open set `O` of a finite-dimensional real vector space `E`, and `U ⊆ ℂ` open. If `u` is `C¹` on
`U`, `J`-holomorphic on `U` and maps `U` into `O`, then `u` is `C^∞` on `U`. -/
theorem contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u U) (hhol : IsJHolomorphicOn J U u) (hmaps : Set.MapsTo u U O) :
    ContDiffOn ℝ ∞ u U := by
  sorry

end JHolomorphic

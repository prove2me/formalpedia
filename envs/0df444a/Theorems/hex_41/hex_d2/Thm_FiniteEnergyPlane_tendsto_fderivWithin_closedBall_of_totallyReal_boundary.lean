-- Prove2me | Theorems.hex_41.hex_d2.Thm_FiniteEnergyPlane_tendsto_fderivWithin_closedBall_of_totallyReal_boundary
-- name    : FiniteEnergyPlane.tendsto_fderivWithin_closedBall_of_totallyReal_boundary
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:38:28.031649+00:00
-- url     : https://prove2.me/theorems/41d2f952-f225-5562-8a49-efb96af3e5e2
-- title:
--   C1 convergence of pseudoholomorphic disks at boundary points on a totally real submanifold
-- statement:
--   Let $E,F$ be finite-dimensional real vector spaces, $O\subseteq E$ open, $J_\nu\to J$ in $C^\infty_{loc}(O)$ smooth almost complex structures on $O$. Let $f:F\to E$ be $C^\infty$, injective and immersive on an open set $U\subseteq F$, and suppose that $f(U)$ is totally real of middle dimension: $E=P\oplus J(f(y))P$ with $P=Df(y)F$ for every $y\in U$. Let $K\subseteq U$ be compact.
--
--   Let $|z_0|=1$, $\delta>0$ and $D_\delta=\{|z|\le 1,\ |z-z_0|<\delta\}$. Let $u_\nu:D_\delta\to E$ be $C^1$, $J_\nu$-holomorphic on the interior points $|z|<1$, with $u_\nu(z)\in f(K)$ whenever $|z|=1$. Suppose $u_\nu\to v$ uniformly on $D_\delta$, with $v$ continuous and $v(z_0)\in O$. Then $v$ is $C^\infty$ at $z_0$ within the closed unit disk, and
--   $$Du_\nu(z)\to Dv(z_0)\qquad\text{as }\nu\to\infty,\ z\to z_0,\ |z|\le1 .$$
--
--   **Role.** Upgrades $C^0$ closeness of pseudoholomorphic disks with boundary on a totally real surface to $C^1$ closeness at the boundary, with no assumption on energy or derivatives. Used for the comparison of nearby punctured disks in Hofer–Wysocki–Zehnder (1999), § 11.
--
--   **Formalization note.** Derivatives are `fderivWithin` in `closedBall 0 1`; the joint limit is along `atTop ×ˢ 𝓝[closedBall 0 1] z₀`. The set $f(U)$ need not be embedded: only the compact part $f(K)$ carries boundary values.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Theorems 22-24; H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- `C¹` convergence at a boundary point of the disk, from uniform convergence. Let `J_ν → J` in `C^∞_loc` be smooth
almost complex structures on an open set `O` of a finite-dimensional space `E`. Let `f : F → E` be `C^∞`, injective
and immersive on an open set `U`, with `E = P ⊕ J(f y) P` for `P = Df(y) F` at every `y ∈ U`, and let `K ⊆ U` be
compact. Let `|z₀| = 1`, `δ > 0`, and let `u_ν` be `C¹` on `{|z| ≤ 1, |z - z₀| < δ}`, `J_ν`-holomorphic in its
interior, with `u_ν(z) ∈ f(K)` for `|z| = 1`. If `u_ν → v` uniformly there, `v` is continuous and `v z₀ ∈ O`, then
`v` is `C^∞` at `z₀` within the closed unit disk, and `Du_ν(z) → Dv(z₀)` as `ν → ∞` and `z → z₀` in the closed
unit disk, derivatives being taken within the closed unit disk. -/
theorem tendsto_fderivWithin_closedBall_of_totallyReal_boundary {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (htr : ∀ y ∈ U, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ) (hδ : 0 < δ) (u : ℕ → ℂ → E) (v : ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) (closedBall 0 1 ∩ ball z₀ δ))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) (ball 0 1 ∩ ball z₀ δ) (u ν))
    (hb : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₀ δ, u ν z ∈ f '' K)
    (hv : ContinuousOn v (closedBall 0 1 ∩ ball z₀ δ))
    (hvO : v z₀ ∈ O)
    (hlim : TendstoUniformlyOn u v atTop (closedBall 0 1 ∩ ball z₀ δ)) :
    ContDiffWithinAt ℝ ∞ v (closedBall 0 1) z₀ ∧
      Tendsto (fun q : ℕ × ℂ => fderivWithin ℝ (u q.1) (closedBall 0 1) q.2)
        (atTop ×ˢ 𝓝[closedBall 0 1] z₀) (𝓝 (fderivWithin ℝ v (closedBall 0 1) z₀)) := by
  sorry

end FiniteEnergyPlane

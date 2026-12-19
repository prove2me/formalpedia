-- Prove2me | Theorems.hex_42.hex_30.Thm_FiniteEnergyPlane_isExpC1Close_of_loopClose_puncturedDisk
-- name    : FiniteEnergyPlane.isExpC1Close_of_loopClose_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T22:28:08.976734+00:00
-- url     : https://prove2.me/theorems/4230572a-4161-5918-bd85-6db582284a46
-- title:
--   Punctured disks close to a fixed embedded punctured disk, with close boundary loops, are $C^1$-close to it with exponential control on the ends
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with $\mu_{CZ}\ge3$. Let $\Lambda$ be a separable real Banach space, $\delta>0$ and $p\mapsto J_p$ a family of complex structures on $\xi$ such that $J_p$ is $d\lambda_0$-compatible for $\|p\|<\delta$ and $(p,y)\mapsto J_p(y)$ is $C^\infty$.
--
--   Call $(p,\Gamma,u)$ a *bad disk* if $\|p\|<\delta$ and $u$ is an embedded punctured $\tilde J_p$-holomorphic disk with boundary loop in $e(B_\rho)$ winding once around $e(z_0)$, with $\int u^*d\lambda>0$ and a nonempty set $\Gamma$ of punctures, each negative and asymptotic to a periodic Reeb orbit of period at most $C$. Fix a bad disk $(p_0,\Gamma_0,u_0)$.
--
--   Write $\varphi(y)=(a(y),\pi(y))\in\mathbb{R}\times\mathbb{R}^4$ for the symplectization coordinate and the radial projection to $S$, with the product metric. A bad disk $(p,\Gamma,u)$ is *$\eta$-close* to $(p_0,\Gamma_0,u_0)$ if $\|p-p_0\|<\eta$; there is a bijection $\sigma:\Gamma\to\Gamma_0$ with $|z-\sigma(z)|<\eta$ for all $z\in\Gamma$ such that for every $z\in\Gamma$ and all $(\tau,t)$ with $e^{-2\pi\tau}<2\eta$,
--   $$\operatorname{dist}\big(\varphi(u(z+e^{-2\pi(\tau+it)})),\ \varphi(u_0(\sigma(z)+e^{-2\pi(\tau+it)}))\big)<\eta;$$
--   and $\operatorname{dist}(\varphi(u(z)),\varphi(u_0(z)))<\eta$ at every point $z$ of the closed unit disk whose distance to $\Gamma\cup\Gamma_0$ is at least $\eta$. In addition, the boundary loops are uniformly $\eta$-close in the parameter plane: writing $u(e^{2\pi it})=e(c(t))$ and $u_0(e^{2\pi it})=e(c_0(t))$ with $c(t),c_0(t)\in B_\rho$, we have $|c(t)-c_0(t)|<\eta$ for all $t\in\mathbb{R}$.
--
--   For $r,\alpha,\eta$ we use the closeness `FiniteEnergyPlane.IsExpC1Close` (definition `FiniteEnergyPlane_ExpC1Close`): $(\Gamma,u)$ is $\eta$-close to $(\Gamma_0,u_0)$ in $C^1$ with exponential rate $\alpha$ on the ends of radius $2r$ if a bijection $\sigma:\Gamma\to\Gamma_0$ moves each puncture by less than $\eta$, the symplectization coordinates $\varphi=(a,\pi)$ of $u$ and $u_0$ and their first derivatives differ by less than $\eta$ at every point of the closed unit disk at distance at least $r$ from $\Gamma\cup\Gamma_0$, and on each end, in cylindrical coordinates $(s,t)$ with $e^{-2\pi s}<2r$ and after a shift of these coordinates, the end of $u$ at $z$ and that of $u_0$ at $\sigma(z)$ and their first derivatives differ by at most $\eta e^{-\alpha s}$.
--
--   Then there are $\alpha>0$ and $r_1>0$ such that for every $0<r\le r_1$ and every $\varepsilon'>0$ there is $\varepsilon>0$ such that every bad disk $(p,\Gamma,u)$ that is $\eta$-close to $(p_0,\Gamma_0,u_0)$ for some $0<\eta\le\varepsilon$ is $\varepsilon'$-close to $(\Gamma_0,u_0)$ in $C^1$ with exponential rate $\alpha$ on the ends of radius $2r$.
--
--   Role: compares the end-sensitive $C^0$ closeness of punctured disks used to cover the bad disks with the $C^1$ closeness with exponential control on the ends used by local Fredholm charts, in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999); used for `FiniteEnergyPlane.exists_fredholm_chart_loopClose_puncturedDisk`.
--
--   **Formalization Note** The hypotheses are word for word those of `FiniteEnergyPlane.exists_fredholm_chart_puncturedDisk`: `IsStrictlyStarShapedLevel`, `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsDiskCurve` (with $A=B_\rho$), `IsEmbeddedOnDisk`, `dlambdaEnergy` on the open unit disk minus the punctures, `IsNondegenerateEnd` along `cylEndAt z` with sign $-1$ over some `ReebOrbit` $Q$ with `Q.T ≤ C`, $\mu_{CZ}\ge3$ as `ReebOrbit.IsCZAtLeast 3`, `IsCompatibleXiStructure` and `ContDiff ℝ ∞` of `(p, y) ↦ J p y`. In the formal statement $\varphi(y)$ is `(aCoord H y, proj H y)` in `ℝ × V 1` (sup metric), the point $z+e^{-2\pi(\tau+it)}$ is `cylEndAt z τ t`, the bijection is an `Equiv` between the Finsets coerced to types, and the distance from $z$ to $\Gamma\cup\Gamma_0$ being at least $\eta$ is written `∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w`. The conclusion is `IsExpC1Close H r α ε' Γ u Γ₀ u₀`. Closeness of the boundary loops is the hypothesis `∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧ HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η` (`HasDiskBoundary` is the boundary clause of `IsDiskCurve`; such loops are unique because `e` is injective on `ball 0 ρ`).
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: closeness of punctured disks near a fixed one,
including closeness of the boundary loops in the parameter plane, upgrades to `C¹` closeness with exponential
control on the ends. Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`exists_fredholm_chart_puncturedDisk`, and `η`-closeness as there. Then there are `α > 0` and `r₁ > 0` such
that for every `0 < r ≤ r₁` and every `ε' > 0` there is `ε > 0` such that every disk `u` of the same kind for
`J̃ p`, with `‖p‖ < δ`, that is `η`-close to `(p₀, Γ₀, u₀)` for some `0 < η ≤ ε`, and whose boundary loop is uniformly `η`-close to that of `u₀` in the parameter plane: the loops `c`, `c₀` with `u (e^{2πit}) = e (c t)` and `u₀ (e^{2πit}) = e (c₀ t)` given by `IsDiskCurve` satisfy `dist (c t) (c₀ t) < η` for all `t`,
satisfies `IsExpC1Close H r α ε' Γ u Γ₀ u₀`. -/
theorem isExpC1Close_of_loopClose_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ α : ℝ, 0 < α ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ ε' : ℝ, 0 < ε' →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η →
          (∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
            ∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
            HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
          IsExpC1Close H r α ε' Γ u Γ₀ u₀ := by
  sorry

end FiniteEnergyPlane

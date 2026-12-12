-- Prove2me | Theorems.hex_26.hex_cb.Thm_FiniteEnergyPlane_exists_fredholm_cover_puncturedDisk_of_family
-- name    : FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk_of_family
-- status  : Open
-- author  : @Mazecto
-- created : 2026-12-12T10:15:39.976932+00:00
-- url     : https://prove2.me/theorems/26cb989d-e312-50b4-8cd0-6caaa3f69600
-- title:
--   Given a Banach family of compatible structures with dense parameter derivatives, embedded punctured disks with negative punctures of index at least 3 are zeros of countably many Fredholm maps
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with $\mu_{CZ}\ge3$.
--
--   Let $\Lambda$ be a separable real Banach space, $p\mapsto J_p$ ($p\in\Lambda$) a family of maps $\mathbb{R}^4\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ and $\delta\in\mathbb{R}$ such that:
--
--   - $J_p$ is a smooth $d\lambda_0$-compatible complex structure on $\xi$ whenever $\|p\|<\delta$;
--   - $(p,y)\mapsto J_p(y)$ is $C^\infty$ on $\Lambda\times\mathbb{R}^4$;
--   - for every $p$ with $\|p\|<\delta$, every smooth $A$ tangent to the compatible structures at $J_p$ (for $x\in S$ and $v,w\in\xi_x$: $A(x)v\in\xi_x$, $A(x)J_p(x)v=-J_p(x)A(x)v$ and $\omega_0(A(x)v,J_p(x)w)+\omega_0(J_p(x)v,A(x)w)=0$) and every $\varepsilon>0$, there is $q\in\Lambda$ with $|\partial_qJ_p(x)v-A(x)v|\le\varepsilon|v|$ for all $x\in S$, $v\in\xi_x$.
--
--   Call a map $u$ a *bad disk for* $J$ if it is an embedded punctured $\tilde J$-holomorphic disk such that
--
--   1. its boundary loop lies in $e(B_\rho)$ and has winding number $1$ around $e(z_0)$;
--   2. $\int u^*d\lambda>0$;
--   3. its set of punctures is nonempty, and every puncture is negative and asymptotic to a periodic Reeb orbit of period at most $C$.
--
--   Then there are countably many data $(E_i,Z_i,U_i,F_i)_{i\in\mathbb{N}}$, where $E_i$ is a separable real Banach space, $Z_i$ a real Banach space, $U_i\subseteq\Lambda\times E_i$ open and $F_i:\Lambda\times E_i\to Z_i$ of class $C^1$ on $U_i$, such that:
--
--   - at every zero $(p,x)\in U_i$ of $F_i$, the derivative $DF_i(p,x)$ is onto and the partial derivative $D_xF_i(p,x)$ is Fredholm of negative index;
--   - for every $p$ with $\|p\|<\delta$ and every bad disk $u$ for $J_p$ there are $i$ and $x\in E_i$ with $(p,x)\in U_i$ and $F_i(p,x)=0$.
--
--   Role: the Fredholm description, with negative index, of the embedded punctured disks of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999), over any Banach family of compatible structures whose parameter derivatives are dense. It is the curve part of `FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk`.
--
--   **Formalization Note** The hypotheses on $S$, $e$, $z_0$, $C$ and the bad-disk conditions are word for word those of `FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk`: `IsStrictlyStarShapedLevel`, `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsDiskCurve` (with $A=B_\rho$), `IsEmbeddedOnDisk`, `dlambdaEnergy` on the open unit disk minus the punctures, and `IsNondegenerateEnd` along `cylEndAt z` with sign $-1$ over some `ReebOrbit` $Q$ with `Q.T ≤ C`; $\mu_{CZ}\ge3$ is `ReebOrbit.IsCZAtLeast 3`. Periods are those of `ReebOrbit H`, not necessarily minimal. The family hypotheses are word for word the conclusions of `FiniteEnergyPlane.exists_xiStructure_parameter_family`: compatibility is `IsCompatibleXiStructure`, smoothness is `ContDiff ℝ ∞` of `(p, y) ↦ J p y`, $\xi_x$ is `IsInXi H x`, $\omega_0$ is `omega0`, and $\partial_qJ_p(x)$ is `fderiv ℝ (fun p' => J p' x) p q`. The Banach spaces are types in `Type`; Fredholm is Mathlib's `ContinuousLinearMap.IsFredholm`, the index is `FredholmBanach.index`, $D_xF_i(p,x)$ is `(fderiv ℝ (F i) (p, x)).comp (ContinuousLinearMap.inr ℝ Λ (E i))` and "onto" is `(fderiv ℝ (F i) (p, x)).range = ⊤`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11, Theorem 1.15 and Lemma 11.1; U. Hryniewicz, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, Theorem 3.6

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11. Setting of
`exists_xiClose_forall_not_puncturedDisk`, for an arbitrary family `p ↦ J p` over a separable Banach
space `Λ` such that `J p` is compatible for `‖p‖ < δ`, `(p, y) ↦ J p y` is `C^∞`, and at every
`‖p‖ < δ` the derivatives `q ↦ ∂_q J p` are dense, uniformly on `S` and restricted to `ξ`, among the
smooth fields tangent to the compatible structures at `J p`. Then there are countably many `C¹` maps
`F i : Λ × E i → Z i` on open sets `U i` (`E i` separable Banach, `Z i` Banach) such that:
* at every zero `(p, x) ∈ U i` of `F i`, the derivative of `F i` is onto and its partial derivative in
  `x` is Fredholm of negative index;
* for `‖p‖ < δ`, every embedded punctured `J̃ p`-holomorphic disk with boundary on `e`, winding once
  around `e z₀`, with `∫ u*dλ > 0` and a nonempty set of punctures, all negative and asymptotic to
  orbits of period at most `C`, yields a zero `(p, x) ∈ U i` of some `F i`. -/
theorem exists_fredholm_cover_puncturedDisk_of_family (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖) :
    ∃ (E Z : ℕ → Type) (_ : ∀ i, NormedAddCommGroup (E i)) (_ : ∀ i, NormedSpace ℝ (E i))
      (_ : ∀ i, CompleteSpace (E i)) (_ : ∀ i, TopologicalSpace.SeparableSpace (E i))
      (_ : ∀ i, NormedAddCommGroup (Z i)) (_ : ∀ i, NormedSpace ℝ (Z i))
      (_ : ∀ i, CompleteSpace (Z i))
      (U : ∀ i, Set (Λ × E i)) (F : ∀ i, Λ × E i → Z i),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (F i) (U i)) ∧
      (∀ i, ∀ q ∈ U i, F i q = 0 →
        (fderiv ℝ (F i) q).range = ⊤ ∧
          ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i))).IsFredholm ∧
          FredholmBanach.index ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i)))
            < 0) ∧
      ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty →
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ∃ i, ∃ x : E i, (p, x) ∈ U i ∧ F i (p, x) = 0 := by
  sorry

end FiniteEnergyPlane

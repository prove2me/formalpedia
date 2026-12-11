-- Prove2me | Theorems.hex_2b.hex_c6.Thm_FiniteEnergyPlane_exists_fredholm_cover_puncturedDisk
-- name    : FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk
-- status  : Open
-- author  : @Mazecto
-- created : 2026-12-11T17:46:16.987646+00:00
-- url     : https://prove2.me/theorems/2bc63ba9-6943-5042-b233-f3fcf0a29077
-- title:
--   Embedded punctured disks with negative punctures of index at least 3 are zeros of countably many negative-index Fredholm maps
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with $\mu_{CZ}\ge3$, and let $J_0$ be a compatible structure.
--
--   Call a map $u$ a *bad disk for* $J$ if it is an embedded punctured $\tilde J$-holomorphic disk such that
--
--   1. its boundary loop lies in $e(B_\rho)$ and has winding number $1$ around $e(z_0)$;
--   2. $\int u^*d\lambda>0$;
--   3. its set of punctures is nonempty, and every puncture is negative and asymptotic to a periodic Reeb orbit of period at most $C$.
--
--   Then there are a separable real Banach space $\Lambda$, a family $p\mapsto J_p$ ($p\in\Lambda$) and $\delta>0$ such that:
--
--   - $J_p$ is compatible for $\|p\|<\delta$;
--   - $J_p\to J_0$ in every $C^k(S)$ as $p\to0$: for all $k\ge0$ and $\eta>0$ there is $r>0$ with $\|J_p-J_0\|_{C^k(S)}\le\eta$ whenever $\|p\|<r$;
--
--   and there are countably many data $(E_i,Z_i,U_i,F_i)_{i\in\mathbb{N}}$, where $E_i$ is a separable real Banach space, $Z_i$ a real Banach space, $U_i\subseteq\Lambda\times E_i$ open and $F_i:\Lambda\times E_i\to Z_i$ of class $C^1$ on $U_i$, such that:
--
--   - at every zero $(p,x)\in U_i$ of $F_i$, the derivative $DF_i(p,x)$ is onto and the partial derivative $D_xF_i(p,x)$ is Fredholm of negative index;
--   - for every $p$ with $\|p\|<\delta$ and every bad disk $u$ for $J_p$ there are $i$ and $x\in E_i$ with $(p,x)\in U_i$ and $F_i(p,x)=0$.
--
--   Role: a Fredholm description, with negative index, of the embedded punctured disks of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999) over a Banach family of compatible structures converging to $J_0$. It is used for `FiniteEnergyPlane.exists_xiClose_forall_not_puncturedDisk`.
--
--   **Formalization Note** The hypotheses and the bad-disk conditions are word for word those of `FiniteEnergyPlane.exists_xiClose_forall_not_puncturedDisk`: `IsStrictlyStarShapedLevel`, `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsCompatibleXiStructure`, `IsDiskCurve` (with $A=B_\rho$), `IsEmbeddedOnDisk`, `dlambdaEnergy` on the open unit disk minus the punctures, and `IsNondegenerateEnd` along `cylEndAt z` with sign $-1$ over some `ReebOrbit` $Q$ with `Q.T ≤ C`. Periods are those of `ReebOrbit H`, not necessarily minimal. $C^k(S)$-closeness is `IsXiClose`. The Banach spaces are types in `Type`; Fredholm is Mathlib's `ContinuousLinearMap.IsFredholm`, the index is `FredholmBanach.index`, $D_xF_i(p,x)$ is `(fderiv ℝ (F i) (p, x)).comp (ContinuousLinearMap.inr ℝ Λ (E i))` and "onto" is `(fderiv ℝ (F i) (p, x)).range = ⊤`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 and Theorem 1.15; U. Hryniewicz, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, Theorem 3.6

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11 and Theorem 1.15. Setting of
`exists_xiClose_forall_not_puncturedDisk`. There is a separable Banach space `Λ` of parameters and a
family `p ↦ J p` of compatible structures with `J p → J₀` in every `C^k(S)` as `p → 0`, together with
countably many `C¹` maps `F i : Λ × E i → Z i` on open sets `U i` (`E i` separable Banach, `Z i`
Banach) such that:
* at every zero `(p, x) ∈ U i` of `F i`, the derivative of `F i` is onto and its partial derivative in
  `x` is Fredholm of negative index;
* for `‖p‖ < δ`, every embedded punctured `J̃ p`-holomorphic disk with boundary on `e`, winding once
  around `e z₀`, with `∫ u*dλ > 0` and a nonempty set of punctures, all negative and asymptotic to
  orbits of period at most `C`, yields a zero `(p, x) ∈ U i` of some `F i`. -/
theorem exists_fredholm_cover_puncturedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : NormedSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ), 0 < δ ∧
      (∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p)) ∧
      (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ r > 0, ∀ p : Λ, ‖p‖ < r → IsXiClose H k η (J p) J₀) ∧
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

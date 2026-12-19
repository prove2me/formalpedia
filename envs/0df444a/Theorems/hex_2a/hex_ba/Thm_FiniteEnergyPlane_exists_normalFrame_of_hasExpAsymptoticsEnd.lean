-- Prove2me | Theorems.hex_2a.hex_ba.Thm_FiniteEnergyPlane_exists_normalFrame_of_hasExpAsymptoticsEnd
-- name    : FiniteEnergyPlane.exists_normalFrame_of_hasExpAsymptoticsEnd
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T07:12:12.168715+00:00
-- url     : https://prove2.me/theorems/2aba7c2b-00ab-5f08-908c-4fe2b69db35b
-- title:
--   A transverse frame along a punctured holomorphic disk, adapted to the boundary and the punctures
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped with Reeb field $R$, $e$ an embedded disk in $S$ of radius $\rho$ with nicely elliptic point $z_0$, $J$ a compatible complex structure on $\xi$. Let $(\Gamma_0,u_0)$, $\Gamma_0\neq\emptyset$, be a punctured $\tilde J$-holomorphic disk with boundary on $e(B_\rho)$ (`IsDiskCurve`), whose derivative is injective at every point of $\bar D\setminus\Gamma_0$, and which at every $w\in\Gamma_0$ converges exponentially in $C^\infty$, in the coordinates $z=w+e^{-2\pi(s+it)}$, to the trivial cylinder over a periodic Reeb orbit with sign $-1$.
--
--   Then there are a smooth $N:\bar D\setminus\Gamma_0\to L_{\mathbb R}(\mathbb C,\mathbb R^4)$ and smooth $1$-periodic loops $c,v:\mathbb R\to\mathbb C$ such that
--
--   * $Du_0(z)a+N(z)b=0$ only for $a=b=0$, for all $z\in\bar D\setminus\Gamma_0$;
--   * $|c(t)|<\rho$, $u_0(e^{2\pi it})=e(c(t))$ and $N(e^{2\pi it})1=De(c(t))v(t)$;
--   * for every $w\in\Gamma_0$ there are a periodic orbit $Q$ of period $T$, constants $d,c_1$, $b>0$ and a smooth $1$-periodic $M:\mathbb R\to L_{\mathbb R}(\mathbb C,\mathbb R^4)$ such that $a(u_0)+Ts-d$, $\mathrm{proj}(u_0)-Q(-Tt+c_1)$ and $e^{-2(d-Ts)}N-M(t)$ decay like $e^{-bs}$ in $C^\infty$, and $p\,x+q\,R(x)+M(t)\beta=0$ at $x=Q(-Tt+c_1)$ only for $p=q=0$, $\beta=0$.
--
--   Decay on the end means: $f(s,t)$ is smooth for large $s$ and for every $m$ there are $C,s_1$ with $\|D^mf(s,t)\|\le Ce^{-bs}$ for $s\ge s_1$ and all $t$ (`ExpDecayCInfty f b`).
--
--   Role: supplies the linear data from which graph charts around punctured holomorphic disks are built. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $Du_0$ is `fderivWithin ℝ u₀ (closedBall 0 1)`; $\mathbb R^4$ is `V 1`. Only immersedness of $u_0$ is assumed, not injectivity. The loops $M$ are part of the conclusion and cannot be prescribed in advance.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `S = H⁻¹(1) ⊂ ℝ⁴` be strictly star-shaped, `e` an embedded disk in `S` of radius `ρ` with nicely
elliptic point `z₀`, `J` a compatible complex structure on `ξ`, and `(Γ₀, u₀)` a punctured
`J̃`-holomorphic disk with boundary on `e(B_ρ)`, `Γ₀ ≠ ∅`, immersed on the closed disk minus `Γ₀`. Assume
every end converges exponentially to a trivial cylinder over a periodic orbit with sign `-1`. Then there
are a smooth family of real-linear maps `N z : ℂ → ℝ⁴` complementary to `Du₀(z)`, and smooth `1`-periodic
loops `c, v` in `ℂ` with `c t ∈ B_ρ`, `u₀(e^{2πit}) = e(c t)`, `N(e^{2πit}) 1 = De(c t)(v t)`, such that
at each `w ∈ Γ₀` the rescaled family `e^{-2(d - Ts)} N` converges exponentially in `C^∞` to a smooth
`1`-periodic `M(t)`, and `x`, `R(x)`, `M(t)` are linearly independent along the asymptotic orbit. -/
theorem exists_normalFrame_of_hasExpAsymptoticsEnd (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      Function.Injective (fderivWithin ℝ u₀ (closedBall 0 1) z))
    (hend₀ : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (b : ℝ), 0 < b ∧
      HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b) :
    ∃ (N : ℂ → ℂ →L[ℝ] V 1) (c v : ℝ → ℂ),
      ContDiffOn ℝ ∞ N (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ a b : ℂ,
        fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0) ∧
      ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ v ∧ Function.Periodic c 1 ∧ Function.Periodic v 1 ∧
      (∀ t : ℝ, c t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c t) ∧
        N (ccwLoop 1 t) 1 = fderiv ℝ e (c t) (v t)) ∧
      ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (d c₁ b : ℝ) (M : ℝ → ℂ →L[ℝ] V 1), 0 < b ∧
        ExpDecayCInfty (fun p : ℝ × ℝ => endA H u₀ (cylEndAt w) p + Q.T * p.1 - d) b ∧
        ExpDecayCInfty (fun p : ℝ × ℝ => endW H u₀ (cylEndAt w) p - Q.x (-(Q.T * p.2) + c₁)) b ∧
        ContDiff ℝ ∞ M ∧ Function.Periodic M 1 ∧
        ExpDecayCInfty (fun p : ℝ × ℝ =>
          Real.exp (-(2 * (d - Q.T * p.1))) • N (cylEndAt w p.1 p.2) - M p.2) b ∧
        ∀ (t p q : ℝ) (β : ℂ), p • Q.x (-(Q.T * t) + c₁) + q • reeb H (Q.x (-(Q.T * t) + c₁)) +
          M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0 := by
  sorry

end FiniteEnergyPlane

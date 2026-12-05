-- Prove2me | Theorems.hex_46.hex_5f.Thm_WeilConjectures_Etale_curve_traceDuality_constLam
-- name    : WeilConjectures.Etale.curve_traceDuality_constLam
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:07:28.117275+00:00
-- url     : https://prove2.me/theorems/465f0a1a-9f61-5511-b08b-9d6250f384eb
-- title:
--   Poincaré duality for a smooth curve with constant torsion coefficients
-- statement:
--   $Q=\mathbb Q_\ell/\mathbb Z_\ell$, and $Q_X$ is the constant sheaf. For $U=\bar X\setminus Z$ (inclusion $\bar\jmath$), a trace $\operatorname{Tr}:H^{2d}(\bar X,\bar\jmath_!Q_U)\to Q$ and a sheaf $F$ on $U$, trace duality (Lean `TraceDuality`) means: for $r+s=2d$, $y\mapsto(x\mapsto\operatorname{Tr}(x\circ\bar\jmath_!y))$ is a bijection $\operatorname{Ext}^s_U(F,Q_U)\cong\operatorname{Hom}(H^r(\bar X,\bar\jmath_!F),Q)$.
--
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $\bar C$ integral, proper and smooth of relative dimension $1$ over $K$, and $i:D\to\bar C$ a closed immersion with $D$ finite over $K$. There is a trace $\operatorname{Tr}:H^2(\bar C,\bar\jmath_!Q)\to Q$ for which trace duality (with $d=1$) holds for the constant sheaf $\Lambda=\mathbb Z/\ell^{\nu+1}$ on $\bar C\setminus D$, for every $\nu$.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Theorem 24.1 (Poincaré duality for a nonsingular variety over an algebraically closed field), p. 144. M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, Theorem 2.9 (trace and duality for curves), PDF p. 364. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.curve_traceDuality_constLam (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {Cb : Scheme.{0}} [IsIntegral Cb]
    (c : Cb ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i] [IsFinite (i ≫ c)] (hℓ : (ℓ : K) ≠ 0) :
    ∃ Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
        →+ QlZl ℓ,
      ∀ ν : ℕ, TraceDuality ℓ i 1 Tr (const (openCompl i).toScheme (Lam.{0} ℓ ν)) := by sorry

-- Prove2me | Theorems.hex_33.hex_7e.Thm_WeilConjectures_Etale_compactH2IntegralAffine
-- name    : WeilConjectures.Etale.compactH2IntegralAffine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:03.075835+00:00
-- url     : https://prove2.me/theorems/337e8e87-029f-59f4-aa26-173cac6e58e1
-- title:
--   $H^2_c$ of an integral affine curve étale over a smooth curve
-- statement:
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $g:\bar X\to\operatorname{Spec}K$ proper and $i:Z\to\bar X$ a closed immersion whose open complement $X=\bar X\setminus Z$ (with inclusion $\bar\jmath$) is smooth of relative dimension $1$ over $K$. Let $V$ be integral and affine with an étale $j:V\to X$. Then $H^2\big(\bar X,\bar\jmath_!j_!\Lambda\big)\cong\mathbb Z/\ell^{\nu+1}$ as abelian groups, with $\Lambda=\mathbb Z/\ell^{\nu+1}$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, Theorem 2.9 (trace and duality for curves), PDF p. 364. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.compactH2IntegralAffine (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g]
    (i : Zc ⟶ Xb) [IsClosedImmersion i] [SmoothOfRelativeDimension 1 (jCompl i ≫ g)]
    {V : Scheme.{0}} [IsIntegral V] [IsAffine V] (j : V ⟶ (openCompl i).toScheme)
    [AlgebraicGeometry.Etale j] (ν : ℕ) :
    Nonempty (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj
      ((shriek j).obj (const V (Lam.{0} ℓ ν)))) 2 ≃+ ZMod (ℓ ^ (ν + 1))) := by sorry

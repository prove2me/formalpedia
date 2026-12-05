-- Prove2me | Theorems.hex_14.hex_a6.Thm_WeilConjectures_Etale_valuation_eq_adicValuation
-- name    : WeilConjectures.Etale.valuation_eq_adicValuation
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:39.961841+00:00
-- url     : https://prove2.me/theorems/14a62b4e-19bf-5978-a4aa-6d40c4aaa44a
-- title:
--   The valuation of a place agrees with the adic valuation of the corresponding prime
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be smooth of relative dimension $1$ with $X$ integral (universe $0$), $U$ a nonempty affine open and $x\in U$ whose prime $\mathfrak q$ in $\Gamma(X,U)$ is nonzero. For every place $v$ of $K(X)/k$ whose valuation ring is the image of $\mathcal O_{X,x}$, the $\mathfrak q$-adic valuation of $K(X)$ (for the Dedekind domain $\Gamma(X,U)$) equals the valuation of $v$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory AlgebraicGeometry IsDedekindDomain
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
variable [SmoothOfRelativeDimension 1 c]

theorem WeilConjectures.Etale.valuation_eq_adicValuation {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (x : X)
    (hx : x ∈ U) (hq : (hU.primeIdealOf ⟨x, hx⟩).asIdeal ≠ ⊥) :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    letI := isDedekindDomain_affine c hU
    haveI := functionField_isFractionRing_of_isAffineOpen X U hU
    ∀ (v : AlgebraicCurve.Place k X.functionField),
      (algebraMap (X.presheaf.stalk x) X.functionField).range = v.toValuationSubring.toSubring →
      ∀ f : X.functionField,
        (⟨(hU.primeIdealOf ⟨x, hx⟩).asIdeal, inferInstance, hq⟩ :
          HeightOneSpectrum Γ(X, U)).valuation X.functionField f = v.adicValuation f := by sorry

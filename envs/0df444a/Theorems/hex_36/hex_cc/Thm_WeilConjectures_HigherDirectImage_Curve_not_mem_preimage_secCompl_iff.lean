-- Prove2me | Theorems.hex_36.hex_cc.Thm_WeilConjectures_HigherDirectImage_Curve_not_mem_preimage_secCompl_iff
-- name    : WeilConjectures.HigherDirectImage.Curve.not_mem_preimage_secCompl_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:27:51.696462+00:00
-- url     : https://prove2.me/theorems/36ccd84b-c4bd-4c4b-bd25-6d4aa6be49ed
-- title:
--   The preimage of the complement of a section
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. Let $V$ be affine and $t\in\Gamma(X,V)$ with $\ker(\mathrm{secEval})=(t)$; let $\rho:\operatorname{Spec}L\to\operatorname{Spec}R$ ($L$ a field), $Y=X\times_RL$ with $g:Y\to X$, $\sigma_L$ the pulled-back section and $x=\sigma_L(\operatorname{Spec}L)$. A point $y\in Y$ is outside $g^{-1}(X\setminus\sigma(\operatorname{Spec}R))$ iff $y=x$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5f.hex_85.Def_WeilConjectures_HigherDirectImage_CurveSecBC

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}
  {L : Type} [Field L] {ρ : Spec (.of L) ⟶ Spec (.of R)} {Y : Scheme.{0}} {g : Y ⟶ X}
  {cY : Y ⟶ Spec (.of L)}
variable (hσ : σ ≫ c = 𝟙 _) (hP : IsPullback g cY c ρ)

theorem WeilConjectures.HigherDirectImage.Curve.not_mem_preimage_secCompl_iff (hZ : IsClosed (Set.range σ)) (y : Y) :
    y ∉ g ⁻¹ᵁ secCompl σ hZ ↔ y = secBCPt hσ hP := by sorry

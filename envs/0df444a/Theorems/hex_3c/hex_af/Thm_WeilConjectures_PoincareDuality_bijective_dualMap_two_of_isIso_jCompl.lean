-- Prove2me | Theorems.hex_3c.hex_af.Thm_WeilConjectures_PoincareDuality_bijective_dualMap_two_of_isIso_jCompl
-- name    : WeilConjectures.PoincareDuality.bijective_dualMap_two_of_isIso_jCompl
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:59:50.501535+00:00
-- url     : https://prove2.me/theorems/3caf8970-5d84-50aa-8622-8a62f4de7b73
-- title:
--   Duality in degree two for a proper curve
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. `dualMap F r s` is the pairing map $\mathrm{Ext}^s_U(F,\mathbb Q_\ell/\mathbb Z_\ell)\to\operatorname{Hom}(H^r(X,j_!F),\mathbb Q_\ell/\mathbb Z_\ell)$ for $r+s=2d$, built from the trace. When $j$ is an isomorphism and given a trace $H^2(X,j_!\mathbb Q_\ell/\mathbb Z_\ell)\cong\mathbb Q_\ell/\mathbb Z_\ell$, `dualMap` for $\Lambda_\nu$ in degrees $(2,0)$ is bijective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open ExtQ
set_option backward.isDefEq.respectTransparency.types false
variable {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIso (jCompl i)]
variable {K : Type} [Field K] [IsAlgClosed K] [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0)
include c hℓ

theorem WeilConjectures.PoincareDuality.bijective_dualMap_two_of_isIso_jCompl
    (Tr : SmallEtaleCohomology X ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ) (ν : ℕ) :
    Function.Bijective (dualMap ℓ i 1 Tr.toAddMonoidHom
      (const (openCompl i).toScheme (Lam.{0} ℓ ν)) 0 2 rfl) := by sorry

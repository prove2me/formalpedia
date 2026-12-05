-- Prove2me | Theorems.hex_30.hex_e5.Thm_WeilConjectures_Etale_ChartData_psi_snd
-- name    : WeilConjectures.Etale.ChartData.psi_snd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:11.417466+00:00
-- url     : https://prove2.me/theorems/30e544c6-d6e3-59ec-af3f-d245e783803d
-- title:
--   The generic fibre of a chart receives the function field
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $d$ a chart datum: a nonempty affine open $U\subseteq X$ and an étale ring map $\Gamma(X,U)\to B$ with $B$ a Dedekind domain; $L_d=K(X)\otimes_{\Gamma(X,U)}B$. The identification $\psi_d$ of the global sections of the generic fibre of the chart with $L_d$ sends the pullback of $f\in K(X)$ along the second projection to the image of $f$ in $L_d$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap

open WeilConjectures
open WeilConjectures.Etale
open ChartData
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) [IsIntegral X]
variable {X} (d : ChartData X)
attribute [local instance] WeilConjectures.Etale.ChartData.alg
attribute [local instance] WeilConjectures.Curve.rightAlg
variable {Ω : Type} [Field Ω]

theorem WeilConjectures.Etale.ChartData.psi_snd (f : X.functionField) :
    d.ψ ((pullback.snd d.obj.hom (genericMap X)).appTop
      ((Scheme.ΓSpecIso X.functionField).inv f)) = algebraMap X.functionField d.L f := by sorry

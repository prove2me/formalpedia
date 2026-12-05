-- Prove2me | Theorems.hex_11.hex_dc.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_isPullback_toImage
-- name    : WeilConjectures.TraceFormula.ModEll.PNHc.isPullback_toImage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:51.450794+00:00
-- url     : https://prove2.me/theorems/11dc9d8c-389a-5641-a01b-75982a756a57
-- title:
--   A graph-like morphism is cartesian over an open subscheme through its image
-- statement:
--   Let $\gamma:U\to T$ be quasi-compact, $r:T\to Y$, $D\subset Y$ open and $t:U\to D$ an isomorphism with $r\circ\gamma=\iota_D\circ t$. If the induced map `γO γ r D t hγ` into $r^{-1}(D)$ is a closed immersion, then the square formed by $U\to\operatorname{im}\gamma$, $t$, $\operatorname{im}\gamma\to T\xrightarrow{r}Y$ and $\iota_D$ is a pullback square.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_36.Def_WeilConjectures_TraceFormula_OpenPreimageCorestriction

open WeilConjectures WeilConjectures.TraceFormula WeilConjectures.TraceFormula.ModEll
open WeilConjectures.TraceFormula.ModEll.PNHc
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {U T Y : Scheme.{u}} (γ : U ⟶ T) [QuasiCompact γ] (r : T ⟶ Y) (D : Y.Opens)
  (t : U ⟶ D.toScheme) [IsIso t] (hγ : γ ≫ r = t ≫ D.ι)
include hγ

theorem WeilConjectures.TraceFormula.ModEll.PNHc.isPullback_toImage [IsClosedImmersion (γO γ r D t hγ)] :
    IsPullback γ.toImage t (γ.imageι ≫ r) D.ι := by sorry

-- Prove2me | Theorems.hex_13.hex_03.Thm_WeilConjectures_CurveTrace_CurveExtension_generic_comp_base
-- name    : WeilConjectures.CurveTrace.CurveExtension.generic_comp_base
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:08:02.292709+00:00
-- url     : https://prove2.me/theorems/1303e479-250b-587e-8242-c57b6459c78f
-- title:
--   The generic point composed with the structure map
-- statement:
--   For an integral scheme $X$ (universe $0$) and $c:X\to\operatorname{Spec}k$, the composite $\operatorname{Spec}k(X)\to X\to\operatorname{Spec}k$ is the spectrum of $k\to k(X)$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

open WeilConjectures
open CategoryTheory AlgebraicGeometry AlgebraicCurve
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k))

theorem WeilConjectures.CurveTrace.CurveExtension.generic_comp_base : genericMap X ≫ c =
    Spec.map (CommRingCat.ofHom (baseToFunctionField c)) := by sorry

-- Prove2me | Theorems.hex_42.hex_4f.Thm_WeilConjectures_CurveTrace_CurveExtension_extend_generic
-- name    : WeilConjectures.CurveTrace.CurveExtension.extend_generic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:10.874947+00:00
-- url     : https://prove2.me/theorems/424f8a84-2a16-54b9-9820-93ec7267cf47
-- title:
--   Rational maps from a smooth curve to a proper scheme extend
-- statement:
--   Let $X$ be integral, smooth of relative dimension $1$ over a field $k$ (universe $0$), and $d:Y\to\operatorname{Spec}k$ proper. Every $k$-morphism $\operatorname{Spec}k(X)\to Y$ from the generic point extends to a $k$-morphism $X\to Y$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

open WeilConjectures
open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [SmoothOfRelativeDimension 1 c]
include c

theorem WeilConjectures.CurveTrace.CurveExtension.extend_generic (d : Y ⟶ Spec (CommRingCat.of k)) [IsProper d]
    (f : Spec X.functionField ⟶ Y) (hf : f ≫ d = genericMap X ≫ c) :
    ∃ g : X ⟶ Y, g ≫ d = c ∧ genericMap X ≫ g = f := by sorry

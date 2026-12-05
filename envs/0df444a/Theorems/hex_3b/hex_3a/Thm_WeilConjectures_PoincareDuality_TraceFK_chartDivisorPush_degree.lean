-- Prove2me | Theorems.hex_3b.hex_3a.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorPush_degree
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartDivisorPush_degree
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:53:28.001953+00:00
-- url     : https://prove2.me/theorems/3b3a3706-15bd-445f-a1d5-defd0761e483
-- title:
--   Pushforward of divisors preserves the total degree
-- statement:
--   Here $f:X\to Y$ is a finite morphism of smooth curves over $k$ with structure maps $c_X$, $c_Y$, and `Dq c` the sheaf of divisors on the $k$-points. For $V$ quasi-compact étale over $Y$, the sum of the coefficients of the pushforward of a divisor $z$ on $f^{-1}(V)$ equals the sum of the coefficients of $z$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_52.hex_7e.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)
  [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY]
set_option backward.isDefEq.respectTransparency.types false
include hf

theorem WeilConjectures.PoincareDuality.TraceFK.chartDivisorPush_degree (V : Y.Etale) [CompactSpace V.left]
    (z : ToType ((Dq cX).obj.obj (op ((smallEtaleBaseChange f).obj V)))) :
    (∑ᶠ y : (etalePt (kPts cY)).obj V,
      Cech.val ((chartDivisorPush f cX cY hf).hom.app (op V) z) y) =
      ∑ᶠ t : (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V), Cech.val z t := by sorry

-- Prove2me | Theorems.hex_48.hex_0d.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorComponent_order
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartDivisorComponent_order
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:09:00.33402+00:00
-- url     : https://prove2.me/theorems/480d6f01-ceb8-5d13-acf7-79d0dc52b9bf
-- title:
--   Orders of norms on a chart
-- statement:
--   Here $f:X\to Y$ is a finite morphism of smooth curves over $k$ with structure maps $c_X$, $c_Y$; `Dq c` is the sheaf of divisors on the $k$-points, and `d` an affine integral chart of $Y$. The order at $y$ of the norm of $s$ is the sum of the orders of $s$ at the points above $y$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_60.hex_e6.Def_WeilConjectures_Etale_DivisorD
import Definitions.hex_5f.hex_64.Def_WeilConjectures_PoincareDuality_TraceFKChartFractionSquare
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
variable {k : Type} [Field k] [IsAlgClosed k]
  {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY]
  (dX : ChartData X) (dY : ChartData Y)
  (a : Spec dX.B ⟶ Spec dY.B) [IsFinite a] [Flat a]
  (b : ((smallEtaleBaseChange (genericMap X)).obj dX.obj).left ⟶
    ((smallEtaleBaseChange (genericMap Y)).obj dY.obj).left)
attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartDivisorComponent_order
    (ha : a ≫ dY.obj.hom ≫ cY = dX.obj.hom ≫ cX)
    (hb : b ≫ pullback.fst dY.obj.hom (genericMap Y) =
      pullback.fst dX.obj.hom (genericMap X) ≫ a)
    (y : (etalePt (kPts cY)).obj dY.obj)
    (s : ToType ((Gpush X).obj.obj (op dX.obj))) :
    let : Algebra dY.L dX.L := (chartFractionMap dX dY b).toAlgebra
    finiteExtensionOrder (dY.hos y)
      (Units.map (Algebra.norm dY.L) (Units.map dX.ψ.toMonoidHom (Gm.unit _ s))) =
    ∑ᶠ l : {l : (etalePt (kPts cX)).obj dX.obj // l.1 ≫ a = y.1},
      Cech.val ((divMap cX).hom.app (op dX.obj) s) l.1 := by sorry

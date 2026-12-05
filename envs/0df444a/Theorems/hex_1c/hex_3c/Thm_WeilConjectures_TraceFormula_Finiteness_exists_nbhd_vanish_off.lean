-- Prove2me | Theorems.hex_1c.hex_3c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_nbhd_vanish_off
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_nbhd_vanish_off
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:01.877171+00:00
-- url     : https://prove2.me/theorems/1c3ca410-cb79-545b-8819-ece983088097
-- title:
--   Generically zero sections are supported at one point locally
-- statement:
--   Let $X$ be integral and smooth of relative dimension 1 over a field and `GenericZero X R`. For every section $a$ of $R$ over an étale $V$ and $p\in V$, there is an étale neighbourhood $f:V'\to V$ of $p$ such that $a$ restricts to zero on every étale $T\to V'$ whose image avoids the image of $p$ in $X$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_07.hex_11.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSupport

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]
attribute [local instance] WeilConjectures.Curve.rightAlg WeilConjectures.Curve.genericField
variable {R : SmallEtaleAbelianSheaf X}
set_option maxHeartbeats 1600000
include c

theorem WeilConjectures.TraceFormula.Finiteness.exists_nbhd_vanish_off (hR : GenericZero X R) (V : X.Etale)
    (a : ToType (R.obj.obj (op V))) (p : V.left) :
    ∃ (V' : X.Etale) (f : V' ⟶ V), p ∈ Set.range f.left ∧
      ∀ (T : X.Etale) (m : T ⟶ V'), (∀ t, T.hom t ≠ V.hom p) → R.obj.map (m ≫ f).op a = 0 := by sorry

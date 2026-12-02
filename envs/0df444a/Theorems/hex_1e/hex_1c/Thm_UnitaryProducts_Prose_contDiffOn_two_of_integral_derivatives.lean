-- Prove2me | Theorems.hex_1e.hex_1c.Thm_UnitaryProducts_Prose_contDiffOn_two_of_integral_derivatives
-- name    : UnitaryProducts.Prose.contDiffOn_two_of_integral_derivatives
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:21.260058+00:00
-- url     : https://prove2.me/theorems/1e1c6b63-92ca-5be5-9af3-3146db48baf8
-- title:
--   Prose: cont Diff On two of integral derivatives
-- statement:
--   Lemma A.2(ii): two continuous derivatives obtained by integration imply `C²`
--   on a closed interval, using derivatives within that interval at both endpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L166-L190
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L166-L190

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem UnitaryProducts.Prose.contDiffOn_two_of_integral_derivatives {F G H : ℝ → A} {a b : ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hH : ContinuousOn H (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt F (G s) s)
    (hdd : ∀ s ∈ Ioo a b, HasDerivAt G (H s) s) :
    ContDiffOn ℝ 2 F (Icc a b) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt F (G s) (Icc a b) s) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt G (H s) (Icc a b) s) := by sorry

-- Prove2me | solution 1 for UnitaryProducts.Dressed.hasDerivAt_cellPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:08:06.491811+00:00
-- url     : https://prove2.me/submissions/e4318340-ff5b-43d1-96d0-42a736015dc3

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Theorems.hex_c2.hex_5b.Thm_UnitaryProducts_continuous_evol


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Dressed
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory UnitaryProducts UnitaryProducts.Corrector Real
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Dressed
theorem _root_.solution (h D : 𝕄) (t : ℝ) :
    HasDerivAt (cellPrimitive h D)
      ((t-1/2) • (evol h (-t) * D * evol h t)) t := by
  have hc : Continuous (fun s : ℝ ↦ (s-1/2) • (evol h (-s) * D * evol h s)) :=
    (continuous_id.sub continuous_const).smul
      ((((continuous_evol h).comp continuous_neg).mul continuous_const).mul (continuous_evol h))
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
end UnitaryProducts.Dressed

-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_cellArea_compactFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:38:22.099717+00:00
-- url     : https://prove2.me/submissions/a66ac6fc-a2f9-4476-b075-64b8b28184e0

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
import Theorems.hex_80.hex_bc.Thm_NRR_EMP_VariableBody_continuous_cellArea

set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    {X : Type*} [MetricSpace X]
    (sites : C(X, Config n))
    (hA : 0 < A) (i : Fin n) :
    Continuous fun z :
        BodySpace K A × X × (Fin n → ℝ) =>
      cellArea hA z.1 (sites z.2.1) z.2.2 i := by
  have hmap : Continuous fun z : BodySpace K A × X × (Fin n → ℝ) =>
      (z.1, sites z.2.1, z.2.2) :=
    continuous_fst.prodMk
      ((sites.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
  exact (continuous_cellArea hA i).comp hmap
end NRR.EMP.VariableBody

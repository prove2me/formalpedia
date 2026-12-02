-- Prove2me | Theorems.hex_11.hex_ce.Thm_UnitaryProducts_Corrector_hasDerivWithinAt_complex_clm_comp
-- name    : UnitaryProducts.Corrector.hasDerivWithinAt_complex_clm_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:50.606151+00:00
-- url     : https://prove2.me/theorems/11ce2181-a9fc-55c4-9636-364a2901a8dd
-- title:
--   Corrector: has Deriv Within At complex clm comp
-- statement:
--   Compose a real-parameter derivative with a complex-linear map.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedDerivative.lean#L27-L31
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedDerivative.lean#L27-L31

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_b7.hex_df.Def_UnitaryProducts_PaperProof_MatrixSeries
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.Corrector
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem UnitaryProducts.Corrector.hasDerivWithinAt_complex_clm_comp (L : E →L[ℂ] F)
    {v : ℝ → E} {vd : E} {S : Set ℝ} {s : ℝ}
    (hv : HasDerivWithinAt v vd S s) :
    HasDerivWithinAt (fun t ↦ L (v t)) (L vd) S s := by sorry

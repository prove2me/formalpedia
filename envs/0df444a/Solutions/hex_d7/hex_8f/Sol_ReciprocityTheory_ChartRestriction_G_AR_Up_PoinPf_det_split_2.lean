-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.det_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:24.461904+00:00
-- url     : https://prove2.me/submissions/d150a049-4155-475f-9489-5b91c88c4754

import Definitions.hex_bc.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfG
import Definitions.hex_13.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfH
import Theorems.hex_ce.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_toBlocks_lowerRight_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
theorem _root_.solution {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (M N : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (hM : M.toBlocks₂₂.det ≠ 0) :
    (M * N).toBlocks₂₂.det =
      M.toBlocks₂₂.det * ((M.toBlocks₂₂)⁻¹ * M.toBlocks₂₁ * N.toBlocks₁₂ + N.toBlocks₂₂).det := by
  rw [toBlocks_lowerRight_mul, ← Matrix.det_mul, Matrix.mul_add]
  congr 2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM),
    Matrix.one_mul]
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf

-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.rpow_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:40:56.998709+00:00
-- url     : https://prove2.me/submissions/a24c3306-fcf2-49f4-9ada-b6ef3391d269

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution {x y c b : ℝ} (hy : 0 < y) (hc : 0 < c) (hb : 0 ≤ b) (h : y ≤ c * x) :
    x ^ (-b) ≤ c ^ b * y ^ (-b) := by
  have hx : 0 < x := by
    by_contra hx
    push_neg at hx
    nlinarith
  have hA : 0 < x ^ b := Real.rpow_pos_of_pos hx b
  have hB : 0 < y ^ b := Real.rpow_pos_of_pos hy b
  have hC : 0 < c ^ b := Real.rpow_pos_of_pos hc b
  have key : y ^ b ≤ c ^ b * x ^ b := by
    rw [← Real.mul_rpow hc.le hx.le]
    exact Real.rpow_le_rpow hy.le h hb
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  have e : c ^ b * (y ^ b)⁻¹ - (x ^ b)⁻¹ = (c ^ b * x ^ b - y ^ b) / (x ^ b * y ^ b) := by
    field_simp <;> ring
  have h2 : 0 ≤ (c ^ b * x ^ b - y ^ b) / (x ^ b * y ^ b) :=
    div_nonneg (by linarith) (mul_pos hA hB).le
  linarith
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH

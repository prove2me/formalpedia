-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.norm_power_product_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:34.522492+00:00
-- url     : https://prove2.me/submissions/f58505c8-7331-4f72-b19c-166686638868

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
import Theorems.hex_6f.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_mul_le
import Theorems.hex_2e.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_pos_of_ne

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
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution {a g b : Mat k r} (ha : IsUnit a) (hb : IsUnit b) (hg : g ≠ 0) {A : ℝ} (hA : 0 ≤ A) :
    bcPow A (g : Mt k r) * (bcPow A (a : Mt k r) * bcPow A (b : Mt k r)) ≤ bcPow A ((a * g * b : Mat k r) : Mt k r) := by
  have hagb : a * g * b ≠ 0 := by
    intro h0
    exact hg ((ha.mul_right_eq_zero).mp ((hb.mul_left_eq_zero).mp h0))
  have pa := bc_gN_pos_of_ne ha.ne_zero
  have pb := bc_gN_pos_of_ne hb.ne_zero
  have pg := bc_gN_pos_of_ne hg
  have pagb := bc_gN_pos_of_ne hagb
  have hle : gN (a * g * b) ≤ gN a * gN g * gN b :=
    calc gN (a * g * b) ≤ gN (a * g) * gN b := bc_gN_mul_le _ _
      _ ≤ gN a * gN g * gN b := mul_le_mul_of_nonneg_right (bc_gN_mul_le _ _) pb.le
  show ENNReal.ofReal (gN g ^ (-A)) * (ENNReal.ofReal (gN a ^ (-A)) * ENNReal.ofReal (gN b ^ (-A))) ≤
    ENNReal.ofReal (gN (a * g * b) ^ (-A))
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg pa.le _), ← ENNReal.ofReal_mul (Real.rpow_nonneg pg.le _)]
  apply ENNReal.ofReal_le_ofReal
  calc gN g ^ (-A) * (gN a ^ (-A) * gN b ^ (-A)) = (gN a * gN g * gN b) ^ (-A) := by
        rw [Real.mul_rpow (mul_nonneg pa.le pg.le) pb.le, Real.mul_rpow pa.le pg.le]
        ring
    _ ≤ gN (a * g * b) ^ (-A) := Real.rpow_le_rpow_of_nonpos pagb hle (by linarith)
end ReciprocityTheory.ChartRestriction.DS.Mult1

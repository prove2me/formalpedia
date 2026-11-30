-- Prove2me | solution 1 for CollatzEndpointTransport.FixedTotal.centralRenyiAlpha_lt_log_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T08:38:31.183839+00:00
-- url     : https://prove2.me/submissions/a9c2a38a-e6e5-4f5b-bfcd-5c7e5b880614

import Definitions.hex_02.hex_e8.Def_CollatzEndpointTransport_Linear_FixedTotalCriticalMoment
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.List.DropRight
import Definitions.hex_9e.hex_ba.Def_CollatzEndpointTransport_Linear_CentralRenyiCore
import Theorems.hex_a6.hex_c6.Thm_CollatzEndpointTransport_FixedTotal_centralRenyiAlpha_den_pos
import Theorems.hex_59.hex_77.Thm_CollatzEndpointTransport_FixedTotal_exp_sub_one_div_lt
import Theorems.hex_0e.hex_20.Thm_CollatzEndpointTransport_FixedTotal_increaseFirst_blocks
import Theorems.hex_8d.hex_4f.Thm_CollatzEndpointTransport_FixedTotal_increaseFirst_length
import Theorems.hex_b0.hex_4b.Thm_CollatzEndpointTransport_FixedTotal_prependOne_blocks
import Theorems.hex_97.hex_a5.Thm_CollatzEndpointTransport_FixedTotal_prependOne_length
import Theorems.hex_a4.hex_f3.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_cons
import Theorems.hex_e4.hex_d7.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_nil
import Theorems.hex_31.hex_71.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumerator_prependOne
attribute [local simp] CollatzEndpointTransport.FixedTotal.increaseFirst_blocks
attribute [local simp] CollatzEndpointTransport.FixedTotal.increaseFirst_length
attribute [local simp] CollatzEndpointTransport.FixedTotal.prependOne_blocks
attribute [local simp] CollatzEndpointTransport.FixedTotal.prependOne_length
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_cons
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumerator_prependOne



set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open scoped Real
noncomputable section
namespace CollatzEndpointTransport.FixedTotal
theorem _root_.solution
    {theta : ℝ} (htheta0 : 0 < theta) :
    centralRenyiAlpha theta < Real.log 2 / Real.log 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hxy : theta * Real.log 2 < theta * Real.log 3 :=
    mul_lt_mul_of_pos_left (Real.strictMonoOn_log (by norm_num) (by norm_num)
      (by norm_num)) htheta0
  have hslope := exp_sub_one_div_lt (mul_pos htheta0 hlog2) hxy
  have hexp2 : Real.exp (theta * Real.log 2) = (2 : ℝ) ^ theta := by
    simp [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hexp3 : Real.exp (theta * Real.log 3) = (3 : ℝ) ^ theta := by
    simp [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
  rw [hexp2, hexp3] at hslope
  unfold centralRenyiAlpha
  rw [div_lt_div_iff₀ (centralRenyiAlpha_den_pos htheta0) hlog3]
  rw [div_lt_div_iff₀ (mul_pos htheta0 hlog2) (mul_pos htheta0 hlog3)] at hslope
  nlinarith
end CollatzEndpointTransport.FixedTotal

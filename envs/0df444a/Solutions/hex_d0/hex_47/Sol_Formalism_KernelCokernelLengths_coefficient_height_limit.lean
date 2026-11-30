-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.coefficient_height_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:42:47.853435+00:00
-- url     : https://prove2.me/submissions/f52b7135-90d2-4408-85ac-f8308d53c682

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_bd.hex_27.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_HCoefLim
import Theorems.hex_a9.hex_ec.Thm_Formalism_KernelCokernelLengths_CoefficientHeightLimitLemmas_hCoef_eq
import Theorems.hex_4b.hex_bc.Thm_Formalism_KernelCokernelLengths_CoefficientHeightLimitLemmas_P_mono
import Theorems.hex_fe.hex_16.Thm_Formalism_KernelCokernelLengths_CoefficientHeightLimitLemmas_P_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas
namespace Formalism.KernelCokernelLengths
theorem _root_.solution : Formalism.KernelCokernelLengths.HCoefLim := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    rw [hCoef_eq x (by linarith), hCoef_eq y (by linarith)]
    apply P_mono
    · have : 0 < y - 1 := by linarith
      positivity
    · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · intro x hx
    rw [hCoef_eq x (by linarith)]
    apply P_ge
    have : 0 < x - 1 := by linarith
    positivity
  · have hs : Filter.Tendsto (fun x : ℝ => 1 / (x - 1)) Filter.atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) Filter.tendsto_id)
      refine h.congr ?_
      intro x
      simp [sub_eq_add_neg]
    have hP : Continuous P := by unfold P; fun_prop
    have h25 : P 0 = 25 := by unfold P; norm_num
    have hlim : Filter.Tendsto (fun x : ℝ => P (1 / (x - 1))) Filter.atTop (nhds 25) := by
      rw [← h25]; exact (hP.tendsto 0).comp hs
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact (hCoef_eq x hx).symm
end Formalism.KernelCokernelLengths

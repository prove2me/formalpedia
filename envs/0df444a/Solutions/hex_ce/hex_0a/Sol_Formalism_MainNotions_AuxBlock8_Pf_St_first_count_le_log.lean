-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.first_count_le_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:51:04.88475+00:00
-- url     : https://prove2.me/submissions/f3260e82-f893-4281-a8bc-d9b61f75d543

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum
import Theorems.hex_ea.hex_a5.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_cGE_nonneg
import Theorems.hex_40.hex_8e.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_inv_delta1
import Theorems.hex_a2.hex_c9.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_Gp_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (s : Scale) (hx : Real.exp 1 ≤ s.x) : (N1 s : ℝ) ≤ cNE s.eps * Real.log s.x := by
  have he := s.eps_pos
  have hx0 : 0 < s.x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hL : 1 ≤ Real.log s.x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hcg := cGE_nonneg s.eps he
  have hd0 : 0 < s.delta1 := by unfold Scale.delta1; exact Real.rpow_pos_of_pos hx0 _
  have hyd : s.x ^ (s.eps / 8) * s.delta1 = 1 := by
    rw [← inv_delta1, one_div, inv_mul_cancel₀ hd0.ne']
  have hGp := Gp_le s hx
  unfold Gp at hGp
  have hG1 : 6 * Real.exp 1 * (goodG' (rG s) s.delta1 (hG s) s.x : ℝ) * s.delta1 ≤
      18 * cGE s.eps * Real.log s.x := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hstep : (goodG' (rG s) s.delta1 (hG s) s.x : ℝ) * s.delta1 ≤ cGE s.eps * Real.log s.x := by
      calc (goodG' (rG s) s.delta1 (hG s) s.x : ℝ) * s.delta1
          ≤ cGE s.eps * Real.log s.x * s.x ^ (s.eps / 8) * s.delta1 :=
            mul_le_mul_of_nonneg_right hGp hd0.le
        _ = cGE s.eps * Real.log s.x := by rw [mul_assoc _ (s.x ^ _), hyd, mul_one]
    have hcl : 0 ≤ cGE s.eps * Real.log s.x := mul_nonneg hcg (by linarith)
    nlinarith [Real.exp_pos 1]
  have hlog2 : 1 / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hG2 : (hG s + 3) * Real.logb 2 s.x ≤ 2 * (2 + 8 * s.eps + 3) * Real.log s.x := by
    unfold Real.logb hG
    have hl2 : 0 < Real.log 2 := by linarith
    rw [mul_div_assoc', div_le_iff₀ hl2]
    have hX : 0 < (2 + 8 * s.eps + 3) * Real.log s.x := mul_pos (by linarith) (by linarith)
    nlinarith [mul_pos hX (sub_pos.2 hlog2)]
  have hmax : max (6 * Real.exp 1 * (goodG' (rG s) s.delta1 (hG s) s.x : ℝ) * s.delta1)
      ((hG s + 3) * Real.logb 2 s.x) ≤ (18 * cGE s.eps + 2 * (2 + 8 * s.eps + 3)) * Real.log s.x := by
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  have hnn : 0 ≤ max (6 * Real.exp 1 * (goodG' (rG s) s.delta1 (hG s) s.x : ℝ) * s.delta1)
      ((hG s + 3) * Real.logb 2 s.x) := le_max_of_le_left (by positivity)
  unfold N1 orbitWindowCount
  push_cast
  have hceil := (Nat.ceil_lt_add_one hnn).le
  unfold cNE
  nlinarith
end Formalism.MainNotions.AuxBlock8.Pf.St

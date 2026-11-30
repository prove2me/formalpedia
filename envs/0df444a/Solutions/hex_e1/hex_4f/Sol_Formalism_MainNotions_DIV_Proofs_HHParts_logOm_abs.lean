-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.logOm_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:38.123105+00:00
-- url     : https://prove2.me/submissions/7dd660dc-7b99-4228-96ed-7ed6f12aabe9

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_fe.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_le
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (hQD : SizeQD L) (hDel : SizeDel L) :
    |L.logOm| ≤ 7 * szPol L := by
  have hr : 1 ≤ D.host.rdE := hQD.2.2.2.2.2.2.1
  have hv : D.host.v = D.host.rdE / 2 := rfl
  have hvpos : 0 < D.host.v := by rw [hv]; linarith
  have hlv1 : -1 ≤ Real.log D.host.v := by
    have : Real.log (1/2) ≤ Real.log D.host.v := Real.log_le_log (by norm_num) (by rw [hv]; linarith)
    have h2 : Real.log (1/2 : ℝ) = - Real.log 2 := by rw [one_div, Real.log_inv]
    have h3 : Real.log (2:ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    linarith
  have hlv2 : Real.log D.host.v ≤ szPol L := by
    have h8 := hDel.2.2.2.2.2.2.2
    have hxm : 1 ≤ L.sc.x ^ szTh L * D.R.m := by
      have : 1 ≤ L.sc.x ^ szTh L := Real.one_le_rpow L.sc.one_lt_alt.le (by unfold szTh; linarith [L.sc.eps_pos])
      have : (2:ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
      nlinarith
    rcases le_or_gt (Real.log D.host.v) 0 with h | h
    · linarith [one_le_szPol L]
    · have : Real.log D.host.v ≤ L.sc.x ^ szTh L * D.R.m * Real.log D.host.v := by nlinarith
      linarith [k_le L]
  have hpi : Real.log Real.pi ≤ 3 := by
    have := Real.log_le_sub_one_of_pos Real.pi_pos; linarith [Real.pi_le_four]
  have hpi0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hdl := hQD.2.2.2.2.2.1
  have hL := L_le L
  have hg1 := Real.eulerMascheroniConstant_lt_two_thirds
  have hg0 := Real.one_half_lt_eulerMascheroniConstant
  have e : L.logOm = Real.eulerMascheroniConstant + (Real.log Real.pi - Real.log D.host.v) - L.logDerivativeAtOne := by
    show Real.eulerMascheroniConstant + Real.log (Real.pi / D.host.v) - L.logDerivativeAtOne = _
    rw [Real.log_div Real.pi_pos.ne' hvpos.ne']
  rw [e, abs_le]
  have := abs_le.1 hdl
  have hx : L.sc.x ^ L.sc.eps = L.sc.L := rfl
  have hP := one_le_szPol L
  constructor <;> linarith [this.1, this.2]
end Formalism.MainNotions.DIV.Proofs.HHParts

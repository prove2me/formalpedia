-- Prove2me | solution 1 for LowRankUnivariateSOS.dot_eq_zero_of_peeling_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:00:54.087115+00:00
-- url     : https://prove2.me/submissions/cfa286a7-be97-4143-adac-77cd9b4b7a7c

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_81.hex_7b.Def_LowRankUnivariateSOS_FactoredCase
import Definitions.hex_0f.hex_35.Def_LowRankUnivariateSOS_PeelingStep
import Theorems.hex_d5.hex_39.Thm_LowRankUnivariateSOS_A_scalePair_left
import Theorems.hex_d5.hex_da.Thm_LowRankUnivariateSOS_A_self_eq_sigma2
import Theorems.hex_47.hex_55.Thm_LowRankUnivariateSOS_A_smul_right
import Theorems.hex_6f.hex_69.Thm_LowRankUnivariateSOS_dot_add_left
import Theorems.hex_ed.hex_9f.Thm_LowRankUnivariateSOS_dot_add_right
import Theorems.hex_d4.hex_f5.Thm_LowRankUnivariateSOS_dot_neg_left
import Theorems.hex_12.hex_03.Thm_LowRankUnivariateSOS_dot_neg_right
import Theorems.hex_f9.hex_a3.Thm_LowRankUnivariateSOS_dot_smul_left
import Theorems.hex_3b.hex_cb.Thm_LowRankUnivariateSOS_dot_smul_right
import Theorems.hex_8e.hex_e9.Thm_LowRankUnivariateSOS_dot_zero_left
import Theorems.hex_f1.hex_5a.Thm_LowRankUnivariateSOS_dot_zero_right
import Theorems.hex_af.hex_51.Thm_LowRankUnivariateSOS_perpPair_fst
import Theorems.hex_4c.hex_a5.Thm_LowRankUnivariateSOS_perpPair_snd
import Theorems.hex_7d.hex_f5.Thm_LowRankUnivariateSOS_scalePair_fst
import Theorems.hex_1a.hex_8e.Thm_LowRankUnivariateSOS_scalePair_snd
import Theorems.hex_48.hex_50.Thm_LowRankUnivariateSOS_sigma2_perpPair
import Theorems.hex_59.hex_fa.Thm_LowRankUnivariateSOS_sigma2_scalePair
import Theorems.hex_93.hex_c8.Thm_LowRankUnivariateSOS_sigma2_smul
import Theorems.hex_40.hex_f1.Thm_LowRankUnivariateSOS_smul_fst
import Theorems.hex_77.hex_86.Thm_LowRankUnivariateSOS_smul_snd
attribute [local simp] LowRankUnivariateSOS.A_scalePair_left
attribute [local simp] LowRankUnivariateSOS.A_self_eq_sigma2
attribute [local simp] LowRankUnivariateSOS.A_smul_right
attribute [local simp] LowRankUnivariateSOS.dot_add_left
attribute [local simp] LowRankUnivariateSOS.dot_add_right
attribute [local simp] LowRankUnivariateSOS.dot_neg_left
attribute [local simp] LowRankUnivariateSOS.dot_neg_right
attribute [local simp] LowRankUnivariateSOS.dot_smul_left
attribute [local simp] LowRankUnivariateSOS.dot_smul_right
attribute [local simp] LowRankUnivariateSOS.dot_zero_left
attribute [local simp] LowRankUnivariateSOS.dot_zero_right
attribute [local simp] LowRankUnivariateSOS.perpPair_fst
attribute [local simp] LowRankUnivariateSOS.perpPair_snd
attribute [local simp] LowRankUnivariateSOS.scalePair_fst
attribute [local simp] LowRankUnivariateSOS.scalePair_snd
attribute [local simp] LowRankUnivariateSOS.sigma2_perpPair
attribute [local simp] LowRankUnivariateSOS.sigma2_scalePair
attribute [local simp] LowRankUnivariateSOS.sigma2_smul
attribute [local simp] LowRankUnivariateSOS.smul_fst
attribute [local simp] LowRankUnivariateSOS.smul_snd


section
noncomputable section
namespace LowRankUnivariateSOS
private theorem linear_nonneg_all_eq_zero {a c : ℝ}
    (h : ∀ η : ℝ, 0 ≤ (2 * η) * a + c) : a = 0 := by
  by_contra ha
  have htwo : (2 : ℝ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hbad : 0 ≤ (2 * (-(c + 1) / (2 * a))) * a + c :=
    h (-(c + 1) / (2 * a))
  have hvalue : (2 * (-(c + 1) / (2 * a))) * a + c = -1 := by
    field_simp [htwo]
    ring
  linarith
section DotForm
variable {B : DotForm}
end DotForm
section DotForm
variable {B : DotForm}
end DotForm
section DotForm
variable {B : DotForm}
end DotForm
end LowRankUnivariateSOS
end
end

set_option autoImplicit true
noncomputable section
open LowRankUnivariateSOS
variable {B : DotForm}
namespace LowRankUnivariateSOS
theorem _root_.solution {p : Poly} {u uImgPrev : UPair} {q : Poly}
    (hsocp : IsSOCP B p u)
    (hprev : ImageOrthogonalResidual B p u uImgPrev)
    (hstep : PeelingStepWitness u uImgPrev q) :
    B q (residual p u) = 0 := by
  let r := residual p u
  have hquad : B hstep.qQuad r = 0 :=
    hprev _ hstep.quad_in_prev_image
  have hη :
      ∀ η : ℝ,
        0 ≤ (2 * η) * B q r +
          (B hstep.sigmaConst r + 2 * B hstep.aConst hstep.aConst) := by
    intro η
    have hh : 0 ≤ hessianTerm B p u (hstep.family η) := hsocp.2 _
    rw [hessianTerm, hstep.A_const η, hstep.sigma_eq η] at hh
    simpa [r, add_assoc, add_left_comm, add_comm, hquad] using hh
  have hzero := linear_nonneg_all_eq_zero hη
  simpa [r] using hzero
end LowRankUnivariateSOS

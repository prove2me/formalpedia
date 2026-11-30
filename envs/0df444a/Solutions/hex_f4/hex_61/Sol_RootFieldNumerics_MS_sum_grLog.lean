-- Prove2me | solution 1 for RootFieldNumerics.MS.sum_grLog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:33:00.659938+00:00
-- url     : https://prove2.me/submissions/18db2c8a-978a-4466-8cda-21645c0a8afa

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_8a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_leadMinor_pos_of_posDef
import Theorems.hex_eb.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_leadMinor_size_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.MS
namespace RootFieldNumerics.MS
theorem _root_.solution {p q : ℕ} {Γ : Matrix (Fin p) (Fin p) ℂ} {Γ' : Matrix (Fin q) (Fin q) ℂ} (h : Γ.PosDef) (h' : Γ'.PosDef)
    (n : ℕ) (hn : n ≤ p + q) : ∑ k ∈ Finset.range n, grLog Γ Γ' k =
      if n ≤ p then Real.log (leadMinor Γ n) / 2
      else Real.log (leadMinor Γ p) / 2 + (Real.log (leadMinor Γ' (p + q - n)) - Real.log (leadMinor Γ' q)) / 2 := by
  induction n with
  | zero => simp [leadMinor_size_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega), grLog]
    by_cases h1 : n < p
    · have a1 := leadMinor_pos_of_posDef h (s := n + 1) h1
      have a2 := leadMinor_pos_of_posDef h (s := n) h1.le
      rw [if_pos h1.le, if_pos h1, if_pos (show n + 1 ≤ p from h1), Real.log_sqrt (div_pos a1 a2).le,
        Real.log_div a1.ne' a2.ne']
      ring
    · have a1 := leadMinor_pos_of_posDef h' (s := p + q - 1 - n + 1) (by omega)
      have a2 := leadMinor_pos_of_posDef h' (s := p + q - 1 - n) (by omega)
      rw [if_neg h1, if_neg (show ¬ n + 1 ≤ p from h1), Real.log_sqrt (div_pos a1 a2).le,
        Real.log_div a1.ne' a2.ne', show p + q - 1 - n + 1 = p + q - n by omega,
        show p + q - 1 - n = p + q - (n + 1) by omega]
      split_ifs with h2
      · obtain rfl : n = p := by omega
        rw [show n + q - n = q by omega]
        ring
      · ring
end RootFieldNumerics.MS

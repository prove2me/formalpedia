-- Prove2me | solution 1 for Sendov.B80_100.pev_Nmomc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T20:00:48.007388+00:00
-- url     : https://prove2.me/submissions/4df4267b-185d-4ad9-aa57-e1664f8f6d96

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_3f.hex_02.Def_Sendov_FiniteRange_Degree80_100
import Theorems.hex_57.hex_a6.Thm_Sendov_gg0_length
import Theorems.hex_f1.hex_57.Thm_Sendov_gg1_length
import Theorems.hex_a7.hex_c1.Thm_Sendov_gg2_length
import Theorems.hex_19.hex_63.Thm_Sendov_l1_cons
import Theorems.hex_fb.hex_e2.Thm_Sendov_l1_nil
import Theorems.hex_0d.hex_06.Thm_Sendov_l1row_cons
import Theorems.hex_e9.hex_a8.Thm_Sendov_l1row_nil
import Theorems.hex_bb.hex_54.Thm_Sendov_npev_cons
import Theorems.hex_f8.hex_af.Thm_Sendov_npev_nil
import Theorems.hex_5a.hex_68.Thm_Sendov_pevZ_cons
import Theorems.hex_11.hex_cc.Thm_Sendov_pevZ_nil
import Theorems.hex_21.hex_34.Thm_Sendov_pev_cons
import Theorems.hex_12.hex_13.Thm_Sendov_pev_nil
import Theorems.hex_e7.hex_2d.Thm_Sendov_pev_wsum_eq_of_packed
import Theorems.hex_fb.hex_1b.Thm_Sendov_qrow_entry_length_le
import Theorems.hex_70.hex_88.Thm_Sendov_qrow_length
import Theorems.hex_a6.hex_ef.Thm_Sendov_rev_cons
import Theorems.hex_0a.hex_90.Thm_Sendov_rev_nil
import Theorems.hex_9e.hex_3a.Thm_Sendov_rowZ_bound
import Theorems.hex_de.hex_19.Thm_Sendov_rowZ_cons
import Theorems.hex_d7.hex_11.Thm_Sendov_rowZ_length
import Theorems.hex_07.hex_c8.Thm_Sendov_rowZ_nil
import Theorems.hex_e4.hex_c8.Thm_Sendov_rscale_length
import Theorems.hex_3a.hex_b0.Thm_Sendov_unpackN_succ
import Theorems.hex_5f.hex_ae.Thm_Sendov_unpackN_zero
import Theorems.hex_f8.hex_7a.Thm_Sendov_unpackZ_succ
import Theorems.hex_81.hex_f4.Thm_Sendov_unpackZ_zero
import Theorems.hex_17.hex_f4.Thm_Sendov_wsumZ_cons
import Theorems.hex_ea.hex_b1.Thm_Sendov_wsumZ_nil
import Theorems.hex_bd.hex_d5.Thm_Sendov_wsum_bound
import Theorems.hex_af.hex_e3.Thm_Sendov_wsum_cons
import Theorems.hex_93.hex_33.Thm_Sendov_wsum_length_le
import Theorems.hex_af.hex_6b.Thm_Sendov_wsum_nil
attribute [local simp] Sendov.gg0_length
attribute [local simp] Sendov.gg1_length
attribute [local simp] Sendov.gg2_length
attribute [local simp] Sendov.l1_cons
attribute [local simp] Sendov.l1_nil
attribute [local simp] Sendov.l1row_cons
attribute [local simp] Sendov.l1row_nil
attribute [local simp] Sendov.npev_cons
attribute [local simp] Sendov.npev_nil
attribute [local simp] Sendov.pevZ_cons
attribute [local simp] Sendov.pevZ_nil
attribute [local simp] Sendov.pev_cons
attribute [local simp] Sendov.pev_nil
attribute [local simp] Sendov.qrow_length
attribute [local simp] Sendov.rev_cons
attribute [local simp] Sendov.rev_nil
attribute [local simp] Sendov.rowZ_cons
attribute [local simp] Sendov.rowZ_length
attribute [local simp] Sendov.rowZ_nil
attribute [local simp] Sendov.rscale_length
attribute [local simp] Sendov.unpackN_succ
attribute [local simp] Sendov.unpackN_zero
attribute [local simp] Sendov.unpackZ_succ
attribute [local simp] Sendov.unpackZ_zero
attribute [local simp] Sendov.wsumZ_cons
attribute [local simp] Sendov.wsumZ_nil
attribute [local simp] Sendov.wsum_cons
attribute [local simp] Sendov.wsum_nil



set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B80_100
namespace Sendov.B80_100
theorem _root_.solution (α : ℝ) :
    pev Nmomc α = pev (wsum Lc 0 (qrow (gg0 80) (gg1 80) (gg2 80) 38)) α := by
  refine pev_wsum_eq_of_packed (gg0 80) (gg1 80) (gg2 80) 38 115 Lc betac
    tauc Nmomc (by norm_num [betac]) (by norm_num [tauc]) ?_ ?_ ?_ ?_ ?_ ?_ α
  · refine rowZ_bound (gg0 80) (gg1 80) (gg2 80) 38 3 betac tauc
      (by norm_num [betac]) (by simp) (by simp) (by simp) ?_
    norm_num [gg0, gg1, gg2, l1, betac, tauc]
  · decide
  · refine wsum_bound (gg0 80) (gg1 80) (gg2 80) 38 Lc betac
      (by norm_num [Lc]) ?_
    norm_num [gg0, gg1, gg2, l1, Lc, betac]
  · decide
  · exact wsum_length_le Lc _ 0
      (qrow_entry_length_le (gg0 80) (gg1 80) (gg2 80) 3 (by simp) (by simp) (by simp) 38)
  · rfl
end Sendov.B80_100

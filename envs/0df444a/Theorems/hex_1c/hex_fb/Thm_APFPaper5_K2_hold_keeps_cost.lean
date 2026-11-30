-- Prove2me | Theorems.hex_1c.hex_fb.Thm_APFPaper5_K2_hold_keeps_cost
-- name    : APFPaper5.K2.hold_keeps_cost
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T20:40:30.424196+00:00
-- url     : https://prove2.me/theorems/1cfbcc5d-d090-4dd6-a53e-2ca618b35e6b
-- title:
--   hold keeps cost
-- statement:
--   Result: hold keeps cost. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem hold_keeps_cost (G : ι → ι → ℝ) (sigma : Equiv.Perm ι) (hk : KeepsTable G sigma)
--       (x : ι → ℝ) : tableForm G (heldAfter sigma x) (heldAfter sigma x) = tableForm G x x
--   ```
--
--   Module context and limits: KeepsTable remains explicit, as do symmetry, faithful diagonal and SourceCounted where used. The author-adopted reading is not a derivation from installed inputs. Inverse permutations and null-combination closure do not establish admitted inverse words or full K2 closure.
--
--   Source scope parameters:
--
--   ```lean
--   universe uI uK
--   variable {ι : Type uI}
--   variable [Fintype ι]
--   variable {D P R Record : Type*} {ι' : Type*} [Fintype ι'] [DecidableEq ι'] [DecidableEq D]
--     [Fintype Record]
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K2_holds_keep_table:75; pullbacks v39; source SHA-256 504b1bcaf41d4218cb5bab47f8fe935a16187393f6044caef3b236d53fed36dd']

import Definitions.hex_d7.hex_7d.Def_APFPaper5_K2_holds_keep_table_Vocabulary
import Definitions.hex_8a.hex_5a.Def_APFPaper5_K2_HoldScore
import Theorems.hex_be.hex_1f.Thm_APFPaper5_K2_rearrangesFamily_id
import Theorems.hex_71.hex_ba.Thm_APFPaper5_K2_rearrangesFamily_comp
import Theorems.hex_7d.hex_f5.Thm_APFPaper5_K2_nothingDrawn_of_rearranges
import Theorems.hex_87.hex_56.Thm_APFPaper5_K2_exists_rearranges_of_nothingDrawn
import Theorems.hex_c9.hex_4d.Thm_APFPaper5_K2_heldAfter_id
import Theorems.hex_fe.hex_88.Thm_APFPaper5_K2_heldAfter_comp
import Theorems.hex_97.hex_2a.Thm_APFPaper5_K2_heldAfter_add
import Theorems.hex_5a.hex_fb.Thm_APFPaper5_K2_heldAfter_smul
import Theorems.hex_7f.hex_7c.Thm_APFPaper5_K2_heldAfter_markClass
import Theorems.hex_22.hex_ee.Thm_APFPaper5_K2_holdScore_id
import Theorems.hex_11.hex_47.Thm_APFPaper5_K2_holdScore_marks
import Theorems.hex_72.hex_f8.Thm_APFPaper5_K2_holdScore_isBilinear
import Theorems.hex_fd.hex_3e.Thm_APFPaper5_K2_holdScore_eq_sum
import Theorems.hex_c0.hex_08.Thm_APFPaper5_K2_reverse_is_inverse_of_keeps
import Theorems.hex_95.hex_fb.Thm_APFPaper5_K2_keeps_of_reverse_is_inverse
import Theorems.hex_c0.hex_0d.Thm_APFPaper5_K2_reverse_is_inverse_iff_keeps
import Theorems.hex_00.hex_c5.Thm_APFPaper5_K2_tableForm_heldAfter_of_keeps
import Theorems.hex_ba.hex_09.Thm_APFPaper5_K2_ends_reversed_of_keeps
import Theorems.hex_bb.hex_e9.Thm_APFPaper5_K2_keepsTable_diag
import Theorems.hex_09.hex_ae.Thm_APFPaper5_K2_not_keepsTable_of_diag_ne
import Theorems.hex_b4.hex_96.Thm_APFPaper5_K2_holdScoreNull_iff_tables
import Theorems.hex_ba.hex_f5.Thm_APFPaper5_K2_source_hold_score_marks
import Theorems.hex_eb.hex_97.Thm_APFPaper5_K2_source_hold_ends_reversed
set_option autoImplicit false
universe apfNative_uI

theorem APFPaper5.K2.hold_keeps_cost :
∀ {ι : Type apfNative_uI} [inst : Fintype.{apfNative_uI} ι] (G : ι → ι → Real) (sigma : Equiv.Perm.{apfNative_uI + 1} ι)
  (hk :
    @APFPaper5.K2.KeepsTable.{apfNative_uI} ι G
      (@DFunLike.coe.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1} (Equiv.Perm.{apfNative_uI + 1} ι) ι
        (fun (x : ι) => ι)
        (@EquivLike.toFunLike.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1} (Equiv.Perm.{apfNative_uI + 1} ι) ι
          ι (@Equiv.instEquivLike.{apfNative_uI + 1, apfNative_uI + 1} ι ι))
        sigma))
  (x : ι → Real),
  @Eq.{1} Real
    (@APFPaper5.K1.tableForm.{apfNative_uI} ι inst G
      (@APFPaper5.K2.heldAfter.{apfNative_uI} ι
        (@DFunLike.coe.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1} (Equiv.Perm.{apfNative_uI + 1} ι) ι
          (fun (x : ι) => ι)
          (@EquivLike.toFunLike.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1} (Equiv.Perm.{apfNative_uI + 1} ι)
            ι ι (@Equiv.instEquivLike.{apfNative_uI + 1, apfNative_uI + 1} ι ι))
          sigma)
        x)
      (@APFPaper5.K2.heldAfter.{apfNative_uI} ι
        (@DFunLike.coe.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1} (Equiv.Perm.{apfNative_uI + 1} ι) ι
          (fun (x : ι) => ι)
          (@EquivLike.toFunLike.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1} (Equiv.Perm.{apfNative_uI + 1} ι)
            ι ι (@Equiv.instEquivLike.{apfNative_uI + 1, apfNative_uI + 1} ι ι))
          sigma)
        x))
    (@APFPaper5.K1.tableForm.{apfNative_uI} ι inst G x x) := by sorry

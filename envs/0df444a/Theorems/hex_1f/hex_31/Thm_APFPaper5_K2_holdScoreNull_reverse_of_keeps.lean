-- Prove2me | Theorems.hex_1f.hex_31.Thm_APFPaper5_K2_holdScoreNull_reverse_of_keeps
-- name    : APFPaper5.K2.holdScoreNull_reverse_of_keeps
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T20:40:20.366198+00:00
-- url     : https://prove2.me/theorems/1f31db68-f316-49a4-8f5a-5a2ff9bff347
-- title:
--   holdScoreNull reverse of keeps
-- statement:
--   Result: holdScoreNull reverse of keeps. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem holdScoreNull_reverse_of_keeps {κ : Type uK} [Fintype κ] (G : ι → ι → ℝ)
--       (hG : ∀ i j, G i j = G j i) (coef : κ → ℝ) (s : κ → Equiv.Perm ι)
--       (hk : ∀ k, KeepsTable G (s k)) (h : HoldScoreNull G coef (fun k => (s k : ι → ι))) :
--       HoldScoreNull G coef (fun k => ((s k).symm : ι → ι))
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
--   ['Theorems.Thm_APFPaper5_K2_holds_keep_table:97; pullbacks v39; source SHA-256 504b1bcaf41d4218cb5bab47f8fe935a16187393f6044caef3b236d53fed36dd']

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
universe apfNative_uI apfNative_uK

theorem APFPaper5.K2.holdScoreNull_reverse_of_keeps :
∀ {ι : Type apfNative_uI} [inst : Fintype.{apfNative_uI} ι] {κ : Type apfNative_uK} [inst_1 : Fintype.{apfNative_uK} κ]
  (G : ι → ι → Real) (hG : ∀ (i j : ι), @Eq.{1} Real (G i j) (G j i)) (coef : κ → Real)
  (s : κ → Equiv.Perm.{apfNative_uI + 1} ι)
  (hk :
    ∀ (k : κ),
      @APFPaper5.K2.KeepsTable.{apfNative_uI} ι G
        (@DFunLike.coe.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1} (Equiv.Perm.{apfNative_uI + 1} ι) ι
          (fun (x : ι) => ι)
          (@EquivLike.toFunLike.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1} (Equiv.Perm.{apfNative_uI + 1} ι)
            ι ι (@Equiv.instEquivLike.{apfNative_uI + 1, apfNative_uI + 1} ι ι))
          (s k)))
  (h :
    @APFPaper5.K2.HoldScoreNull.{apfNative_uI, apfNative_uK} ι inst κ inst_1 G coef fun (k : κ) =>
      @DFunLike.coe.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1} (Equiv.Perm.{apfNative_uI + 1} ι) ι
        (fun (x : ι) => ι)
        (@EquivLike.toFunLike.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1} (Equiv.Perm.{apfNative_uI + 1} ι) ι
          ι (@Equiv.instEquivLike.{apfNative_uI + 1, apfNative_uI + 1} ι ι))
        (s k)),
  @APFPaper5.K2.HoldScoreNull.{apfNative_uI, apfNative_uK} ι inst κ inst_1 G coef fun (k : κ) =>
    @DFunLike.coe.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1}
      (Equiv.{apfNative_uI + 1, apfNative_uI + 1} ι ι) ι (fun (x : ι) => ι)
      (@EquivLike.toFunLike.{apfNative_uI + 1, apfNative_uI + 1, apfNative_uI + 1}
        (Equiv.{apfNative_uI + 1, apfNative_uI + 1} ι ι) ι ι
        (@Equiv.instEquivLike.{apfNative_uI + 1, apfNative_uI + 1} ι ι))
      (@Equiv.symm.{apfNative_uI + 1, apfNative_uI + 1} ι ι (s k)) := by sorry

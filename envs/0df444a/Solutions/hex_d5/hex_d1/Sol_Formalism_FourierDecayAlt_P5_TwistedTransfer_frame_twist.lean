-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.TwistedTransfer.frame_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:17.17719+00:00
-- url     : https://prove2.me/submissions/5a5171b5-302c-4a04-b683-34ee25a48a33

import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
import Theorems.hex_c1.hex_31.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_commute_io_plus_x
import Theorems.hex_ca.hex_d9.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_plus_c
import Theorems.hex_bb.hex_62.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_plus_l
import Theorems.hex_7f.hex_d6.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_plus_F
import Theorems.hex_57.hex_f7.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_commute_io_minus_x
import Theorems.hex_7f.hex_da.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_minus_c
import Theorems.hex_0c.hex_81.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_minus_l
import Theorems.hex_a5.hex_00.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_minus_F
import Theorems.hex_b2.hex_d4.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_cj_io
import Theorems.hex_36.hex_01.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_commute_io_io
import Theorems.hex_06.hex_c5.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_algebraMap
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_14.hex_a8.Thm_Formalism_FourierDecayAlt_P_Fr2_mem_inv
import Theorems.hex_7b.hex_51.Thm_Formalism_FourierDecayAlt_P_Wd11_io_algebraMap
import Theorems.hex_d5.hex_27.Thm_Formalism_FourierDecayAlt_P_Wd2_io_algebraMap
import Theorems.hex_cd.hex_8d.Thm_Formalism_FourierDecayAlt_P_frame_free_of_new_position
import Theorems.hex_07.hex_2d.Thm_Formalism_FourierDecayAlt_P_frame_of_admissible_word
import Theorems.hex_51.hex_56.Thm_P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_add__2c23499f02ff
import Theorems.hex_bc.hex_b8.Thm_P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_mul__5b4d12f83c10
import Theorems.hex_73.hex_9f.Thm_P2M_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_sub__71ab1c38c97f
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e



set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {L : R.LevelData A r} {st : Fr.Start A} {f fi : A} {s : ℂ}
namespace Formalism.FourierDecayAlt.P5.TwistedTransfer
theorem _root_.solution (hL : Fr.IsStarLevel L) (hst : Fr.IsLevelStart L st) (hW : WaveHyp L st f fi s) :
    ∀ w : List (Letter ℂ S), Fr.admitted st w →
      (∀ Y, Commute (io f : SlopeTestRemainingChoices S A) ((Fr.ofWord L st w).x Y)) ∧
      Commute (io f : SlopeTestRemainingChoices S A) (Fr.ofWord L st w).c ∧
      (∀ Y ∈ (Fr.ofWord L st w).inv, Tw f fi s ((Fr.ofWord L st w).l L Y)) ∧
      (Fr.ofWord L st w).F * Vw f s w = io f * (Fr.ofWord L st w).F := by
  intro w
  induction w with
  | nil =>
    intro _
    refine ⟨fun Y => commute_io_io (hW.x Y), Commute.one_right _, fun Y hY => ?_, ?_⟩
    · show Tw f fi s (io (L.l0 Y) + Fr.kapL L * io (st.ee Y))
      have e : (io (L.l0 Y) + Fr.kapL L * io (st.ee Y) : SlopeTestRemainingChoices S A) =
          io (L.l0 Y + L.ζb * L.ζi * L.GGi * st.ee Y) := by
        simp only [Fr.kapL, io_add', io_mul']
      rw [e]
      unfold Tw
      rw [cj_io, hW.l Y hY, io_sub', io_algebraMap]
    · show (1 : SlopeTestRemainingChoices S A) * (io f * 1) = io f * 1
      simp
  | cons l w ih =>
    intro hA
    obtain ⟨hnd, hre, hpt, hpw⟩ := hA
    have hnd' : l.intersection_update_fsHerm_neg_one ∉ w.map Letter.intersection_update_fsHerm_neg_one ∧ (w.map Letter.intersection_update_fsHerm_neg_one).Nodup :=
      List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
    have hpw' := List.pairwise_cons.mp hpw
    have hAw : Fr.admitted st w :=
      ⟨hnd'.2, fun l' h => hre l' (by simp [h]), fun l' h => hpt l' (by simp [h]), hpw'.2⟩
    obtain ⟨ihx, ihc, ihl, ihF⟩ := ih hAw
    have hF := Formalism.FourierDecayAlt.P.frame_of_admissible_word A S r L st w hL hst hAw
    have hfree := Formalism.FourierDecayAlt.P.frame_free_of_new_position A S r L st w l.intersection_update_fsHerm_neg_one hnd'.1
    obtain ⟨p0, p1, pm1, -, -⟩ := hpt l (by simp)
    have hd := hpw'.1
    have m0 : l.pt ∈ (Fr.ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ p0 (fun l' hl' =>
      ⟨fun e => hd l' hl' 0 (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' 1 (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' (-1) (by norm_num) (by push_cast; linear_combination e)⟩)
    have m1 : l.pt + 1 ∈ (Fr.ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ p1 (fun l' hl' =>
      ⟨fun e => hd l' hl' (-1) (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' 0 (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' (-2) (by norm_num) (by push_cast; linear_combination e)⟩)
    have mm1 : l.pt - 1 ∈ (Fr.ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ pm1 (fun l' hl' =>
      ⟨fun e => hd l' hl' 1 (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' 2 (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' 0 (by norm_num) (by push_cast; linear_combination e)⟩)
    by_cases hp : l.plus
    · have e : Fr.ofWord L st (l :: w) = (Fr.ofWord L st w).plus L l.intersection_update_fsHerm_neg_one l.pt := by simp [Fr.ofWord, hp]
      have eV : (Vw f s (l :: w) : SlopeTestRemainingChoices S A) = io f * (ins l.intersection_update_fsHerm_neg_one (lift0 (Uinv (A := A) s)) * UUiw s w) := by
        simp [Vw, UUiw, hp]
      rw [e, eV]
      exact ⟨commute_io_plus_x hW _ hF l.intersection_update_fsHerm_neg_one l.pt ihx, plus_c hW _ hF l.intersection_update_fsHerm_neg_one l.pt ihx ihl ihc m1,
        plus_l hW _ hF l.intersection_update_fsHerm_neg_one l.pt m0 ihx ihl, plus_F hW _ hF l.intersection_update_fsHerm_neg_one l.pt m0 ihx ihl hfree _ ihF⟩
    · have e : Fr.ofWord L st (l :: w) = (Fr.ofWord L st w).minus L l.intersection_update_fsHerm_neg_one l.pt := by simp [Fr.ofWord, hp]
      have eV : (Vw f s (l :: w) : SlopeTestRemainingChoices S A) =
          io f * (ins l.intersection_update_fsHerm_neg_one (lift0 (Uinv (A := A) (star s))) * UUiw s w) := by
        simp [Vw, UUiw, hp]
      rw [e, eV]
      exact ⟨commute_io_minus_x hW _ hF l.intersection_update_fsHerm_neg_one l.pt ihx, minus_c hW _ hF l.intersection_update_fsHerm_neg_one l.pt ihx ihl ihc mm1,
        minus_l hW _ hF l.intersection_update_fsHerm_neg_one l.pt m0 ihx ihl mm1, minus_F hW _ hF l.intersection_update_fsHerm_neg_one l.pt ihx ihl hfree ihc mm1 _ ihF⟩
end Formalism.FourierDecayAlt.P5.TwistedTransfer

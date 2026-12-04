-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.word_nf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:53:28.236786+00:00
-- url     : https://prove2.me/submissions/4923180e-8778-49f1-b4e8-180887c05ea6

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_96.hex_ad.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_gen
import Theorems.hex_10.hex_8a.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_left
import Theorems.hex_72.hex_af.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_step
import Theorems.hex_f9.hex_90.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_letter_mem
import Theorems.hex_4a.hex_9a.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_admissible_tail
import Theorems.hex_0f.hex_3c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_bT
import Theorems.hex_0d.hex_69.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_eU
import Theorems.hex_07.hex_2d.Thm_Formalism_FourierDecayAlt_P_frame_of_admissible_word


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hWS : TL.WordStep) (H : NFHypA L st B K) (hA : TL.AHyp L st) (w : List (Letter ℂ S))
    (hw : admitted st w) (e : Ix S) :
    ((ofWord L st w).F * TL.bTA L w) e e1 ∈ NFs L B (L.Di ^ w.length) w.length := by
  induction w generalizing e with
  | nil =>
    have e0 : ((ofWord L st ([] : List (Letter ℂ S))).F * TL.bTA L []) = 1 := by
      simp [ofWord, Start.frame, TL.bTA, bT]
    rw [e0, Matrix.one_apply]
    split_ifs
    · simpa using nfs_gen (L := L) (P := 1) (n := 0) B.one_mem (h := []) rfl (by simp)
    · exact Submodule.zero_mem _
  | cons l w ih =>
    have hw' := admissible_tail hw
    have hf := frame_of_admissible_word A S r L st w hA.starLev hA.start hw'
    rw [hWS A S r L st l w hA hw e, Matrix.mul_apply]
    refine Submodule.sum_mem _ fun e' _ => nfs_step H ?_ (ih hw' e')
    rw [Matrix.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Submodule.sum_mem _ fun e'' _ => nfs_left ?_
      (letter_mem H hA.starLev l w hf (hw.2.1 l List.mem_cons_self) i e'' e')
    exact SRel.eU (R := memRel B H.starB) l.intersection_update_fsHerm_neg_one i 0 e e''
end Formalism.FourierDecayAlt.P.NormalFormRelations

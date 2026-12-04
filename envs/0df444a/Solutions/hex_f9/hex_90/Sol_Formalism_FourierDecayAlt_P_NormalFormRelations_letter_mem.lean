-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.letter_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:05:56.31716+00:00
-- url     : https://prove2.me/submissions/1bc3ae9f-c6a0-45cc-ae80-bb74fb08ac34

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_16.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_i_15c4c5409a38
import Theorems.hex_74.hex_1d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGG
import Theorems.hex_3b.hex_61.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_Di_Dr
import Theorems.hex_ff.hex_a2.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_Dbi_Drb
import Theorems.hex_ee.hex_f7.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_Dbi_eq
import Theorems.hex_ed.hex_ed.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_f5
import Theorems.hex_ac.hex_39.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_f6
import Theorems.hex_c9.hex_16.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_f7
import Theorems.hex_c3.hex_22.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_one
import Theorems.hex_10.hex_8a.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_left
import Theorems.hex_15.hex_1e.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mA
import Theorems.hex_15.hex_70.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mR
import Theorems.hex_81.hex_e5.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mAv
import Theorems.hex_f9.hex_94.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mRv
import Theorems.hex_bb.hex_62.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_NFHypA_cl
import Theorems.hex_08.hex_d1.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_frame_mem
import Theorems.hex_ad.hex_5b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mul_io_apply
import Theorems.hex_c9.hex_15.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_comm_io
import Theorems.hex_3a.hex_11.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_mul__9f635b7c413b
import Theorems.hex_7f.hex_a8.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_add__733d85f44540
import Theorems.hex_ad.hex_5c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_io_entry_mem
import Theorems.hex_67.hex_3c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_ring_plus
import Theorems.hex_ac.hex_3a.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_ring_minus
import Theorems.hex_9f.hex_e5.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_m_form
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
theorem _root_.solution (H : NFHypA L st B K) (hS : IsStarLevel L) (l : Letter ℂ S) (w : List (Letter ℂ S))
    (hf : IsFrame L (ofWord L st w)) (hY : star l.pt = l.pt) (i : Fin 2) (e e' : Ix S) :
    TL.letterCol L st l w i e e' ∈ NFs L B L.Di 1 := by
  have a1 : L.ζi * L.Ar l.pt ∈ NFs L B L.Di 1 := by
    have := nfs_one (L := L) (P := L.Di) B.one_mem (mA l.pt)
    rwa [one_mul, LevelData.Ahat, ← mul_assoc, Di_Dr] at this
  have a2 : L.ζbi * L.Avr l.pt ∈ NFs L B L.Di 1 := by
    have := nfs_one (L := L) (P := L.Di) H.DDb (mAv l.pt)
    rwa [Dbi_eq, LevelData.Ahatv, ← mul_assoc, Dbi_Drb] at this
  have a3 : L.ζbi * L.GG * (L.l0 l.pt * L.Ar l.pt + L.Br l.pt) ∈ NFs L B L.Di 1 := by
    have := nfs_one (L := L) (P := L.Di) H.DDb (mR l.pt)
    rwa [Dbi_eq, LevelData.R0, ← mul_assoc, ← mul_assoc, Dbi_Drb] at this
  have a4 : L.ζi * L.GG * (L.m0 l.pt * L.Avr l.pt + L.Bvr l.pt) ∈ NFs L B L.Di 1 := by
    have := nfs_one (L := L) (P := L.Di) B.one_mem (mRv l.pt)
    rwa [one_mul, LevelData.R0v, ← mul_assoc, ← mul_assoc, Di_Dr] at this
  unfold TL.letterCol
  by_cases hp : l.plus = true
  · rw [if_pos hp]
    fin_cases i
    · exact io_entry_mem _ a1 e e'
    · have hee := (frame_mem H (S := S) w).2.2.2.2 l.pt
      have e1 : io (L.ζbi * L.GG) * ((ofWord L st w).l L l.pt * io (L.Ar l.pt) + io (L.Br l.pt)) =
          io (L.ζbi * L.GG * (L.l0 l.pt * L.Ar l.pt + L.Br l.pt)) +
            (ofWord L st w).ee l.pt * io (L.ζi * L.Ar l.pt) := by
        rw [FrameData.l, kapL, ring_plus (z := io L.ζi) (by rw [io_mul', f5])
          (comm_io fun i j => H.cl (hee i j) (cζi L)), io_mul', io_add', io_mul', io_mul']
      show (io (L.ζbi * L.GG) * ((ofWord L st w).l L l.pt * io (L.Ar l.pt) + io (L.Br l.pt)) : SlopeTestRemainingChoices S A) e e' ∈ _
      rw [e1, Matrix.add_apply, mul_io_apply]
      exact Submodule.add_mem _ (io_entry_mem _ a3 e e') (nfs_left (hee e e') a1)
  · rw [if_neg hp]
    fin_cases i
    · exact io_entry_mem _ a2 e e'
    · obtain ⟨c, E, hE, hm⟩ := m_form H hS w hf hY
      have cE : E * io (L.ζi * L.GG) = io (L.ζi * L.GG) * E :=
        comm_io fun i j => H.cl (hE i j) (Subring.mul_mem _ (cζi L) (cGG L))
      have q1 : L.ζi * L.GG * ((L.m0 l.pt - c • (L.ζbi * L.GGi)) * L.Avr l.pt + L.Bvr l.pt) =
          L.ζi * L.GG * (L.m0 l.pt * L.Avr l.pt + L.Bvr l.pt) - c • (L.ζi * (L.ζbi * L.Avr l.pt)) := by
        rw [← mul_assoc L.ζi L.ζbi, ← f7 L]
        simp only [sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
        abel
      have e1 : io (L.ζi * L.GG) * ((ofWord L st w).m L l.pt * io (L.Avr l.pt) + io (L.Bvr l.pt)) =
          io (L.ζi * L.GG * ((L.m0 l.pt - c • (L.ζbi * L.GGi)) * L.Avr l.pt + L.Bvr l.pt)) +
            E * io (L.ζbi * L.Avr l.pt) := by
        rw [hm, ring_minus (z := io L.ζbi) (by rw [io_mul', f6]) cE, io_mul', io_add', io_mul', io_mul']
      show (io (L.ζi * L.GG) * ((ofWord L st w).m L l.pt * io (L.Avr l.pt) + io (L.Bvr l.pt)) : SlopeTestRemainingChoices S A) e e' ∈ _
      rw [e1, Matrix.add_apply, mul_io_apply, q1]
      exact Submodule.add_mem _
        (io_entry_mem _ (Submodule.sub_mem _ a4 (Submodule.smul_mem _ _ (nfs_left H.ζi a2))) e e')
        (nfs_left (hE e e') a2)
end Formalism.FourierDecayAlt.P.NormalFormRelations

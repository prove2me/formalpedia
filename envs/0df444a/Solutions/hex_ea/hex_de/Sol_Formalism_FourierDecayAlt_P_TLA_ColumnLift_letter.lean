-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.ColumnLift.letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:13:38.997154+00:00
-- url     : https://prove2.me/submissions/99a0677d-1188-4ce4-b1b1-8098930ad80a

import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Theorems.hex_98.hex_61.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_fnc
import Theorems.hex_c7.hex_47.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_x_site
import Theorems.hex_0d.hex_5c.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_comm_TP
import Theorems.hex_4d.hex_3e.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_comm_TM
import Theorems.hex_10.hex_df.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_colLift
import Theorems.hex_d9.hex_f1.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_s1p
import Theorems.hex_13.hex_50.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_s1m
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_Fr10_io_mul
import Theorems.hex_14.hex_a8.Thm_Formalism_FourierDecayAlt_P_Fr2_mem_inv
import Theorems.hex_c5.hex_09.Thm_Formalism_FourierDecayAlt_P_Fr3_io_add
import Theorems.hex_b4.hex_5f.Thm_Formalism_FourierDecayAlt_P_Fr3_io_mul
import Theorems.hex_72.hex_e3.Thm_Formalism_FourierDecayAlt_P_Fr5_io_mul
import Theorems.hex_4c.hex_b9.Thm_Formalism_FourierDecayAlt_P_Fr6_io_add
import Theorems.hex_8f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr6_io_mul
import Theorems.hex_49.hex_82.Thm_Formalism_FourierDecayAlt_P_Fr6_mG
import Theorems.hex_44.hex_d6.Thm_Formalism_FourierDecayAlt_P_Fr6_mGi
import Theorems.hex_01.hex_c5.Thm_Formalism_FourierDecayAlt_P_Fr7_io_mul
import Theorems.hex_d6.hex_3d.Thm_Formalism_FourierDecayAlt_P_Fr8_io_mul
import Theorems.hex_0c.hex_ff.Thm_Formalism_FourierDecayAlt_P_Fr9_io_add
import Theorems.hex_ed.hex_74.Thm_Formalism_FourierDecayAlt_P_Fr9_mG
import Theorems.hex_dc.hex_2e.Thm_Formalism_FourierDecayAlt_P_Fr9_mGi
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_b3.hex_0c.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drbi_Drb
import Theorems.hex_6d.hex_3d.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dri_Dr
import Theorems.hex_3d.hex_4e.Thm_Formalism_FourierDecayAlt_P_TLA_L1_xi_comm
import Theorems.hex_4d.hex_29.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_add
import Theorems.hex_f8.hex_c6.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_mul
import Theorems.hex_54.hex_90.Thm_Formalism_FourierDecayAlt_P_TLA_M2_xi_comm
import Theorems.hex_24.hex_c8.Thm_Formalism_FourierDecayAlt_P_Wd11_io_mul
import Theorems.hex_a6.hex_85.Thm_Formalism_FourierDecayAlt_P_frame_adjoint_m
import Theorems.hex_07.hex_2d.Thm_Formalism_FourierDecayAlt_P_frame_of_admissible_word
import Theorems.hex_40.hex_b3.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m__58fce9a2b273
import Theorems.hex_17.hex_04.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m_b_af699ddbdd9f
import Theorems.hex_ed.hex_74.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m_bi_d56c9be81408
import Theorems.hex_7d.hex_64.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m_i_b8c0bb40777f
import Theorems.hex_87.hex_99.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m__a48552dddec1
import Theorems.hex_13.hex_31.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_b_7adf99bcd4b9
import Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
import Theorems.hex_ab.hex_c7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_i_a463cf438c72
import Theorems.hex_3c.hex_99.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m__071036119794
import Theorems.hex_01.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_b_8bb7912692ae
import Theorems.hex_b8.hex_76.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_bi_189708a67289
import Theorems.hex_99.hex_c8.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_i_b966c50babe5
import Theorems.hex_5f.hex_b9.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m__99f5b295c9de
import Theorems.hex_01.hex_a7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_b_c2aaaddc0865
import Theorems.hex_29.hex_7c.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_bi_ff10c4ded450
import Theorems.hex_02.hex_fc.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_i_e9f2f11151ee


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.ColumnLift
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.TLA.L1
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.ColumnLift
theorem _root_.solution {L : LevelData A r} {st : Start A} {n : ℕ} {Lf : ℕ → ℕ → A → Prop} (hB : BasicLift) (hLS : LShape)
    (hMS : MShape) (h : AHyp L st) (hS : LiftSys L st n Lf) (hn : r + 1 ≤ n) (l : Letter ℂ S) (w : List (Letter ℂ S))
    (hA : admitted st (l :: w)) (i : Fin 2) (e e' : Ix S) : Lf n (9 * (r + 1) * n) (letterCol L st l w i e e') := by
  have hst := h.start
  have hL := h.starLev
  obtain ⟨hnd, hre, hpt, hpw⟩ := hA
  have hnd' : l.intersection_update_fsHerm_neg_one ∉ w.map Letter.intersection_update_fsHerm_neg_one ∧ (w.map Letter.intersection_update_fsHerm_neg_one).Nodup :=
    List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
  have hpw' := List.pairwise_cons.mp hpw
  have hAw : admitted st w :=
    ⟨hnd'.2, fun l' h => hre l' (by simp [h]), fun l' h => hpt l' (by simp [h]), hpw'.2⟩
  obtain ⟨p0, p1, pm1, -, -⟩ := hpt l (by simp)
  have hd := hpw'.1
  have m0 : l.pt ∈ (ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ p0 (fun l' hl' =>
    ⟨fun e => hd l' hl' 0 (by norm_num) (by push_cast; linear_combination e),
     fun e => hd l' hl' 1 (by norm_num) (by push_cast; linear_combination e),
     fun e => hd l' hl' (-1) (by norm_num) (by push_cast; linear_combination e)⟩)
  have m1 : l.pt + 1 ∈ (ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ p1 (fun l' hl' =>
    ⟨fun e => hd l' hl' (-1) (by norm_num) (by push_cast; linear_combination e),
     fun e => hd l' hl' 0 (by norm_num) (by push_cast; linear_combination e),
     fun e => hd l' hl' (-2) (by norm_num) (by push_cast; linear_combination e)⟩)
  have mm1 : l.pt - 1 ∈ (ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ pm1 (fun l' hl' =>
    ⟨fun e => hd l' hl' 1 (by norm_num) (by push_cast; linear_combination e),
     fun e => hd l' hl' 2 (by norm_num) (by push_cast; linear_combination e),
     fun e => hd l' hl' 0 (by norm_num) (by push_cast; linear_combination e)⟩)
  have hr : star l.pt = l.pt := hre l (by simp)
  obtain ⟨lbP, lbM, laP, laM⟩ := hB A r n L st Lf h hS hn l.pt hr pm1 p0 p1
  obtain ⟨fD, fDb, fDr, fDrb, fDi, fDbi, -⟩ := hS.fns
  have xz : ∀ g ∈ zfns L, ∀ Y, Commute (st.x Y) g := fun g hg Y => hst.x_fn Y g hg
  have hxx : st.xi l.pt * st.x l.pt = 1 := (hst.x_xi l.pt p0).2
  have xiz : ∀ g ∈ zfns L, Commute (st.xi l.pt) g := fun g hg => L1.xi_comm hst p0 (hst.x_fn l.pt g hg)
  have mζ : L.ζ ∈ zfns L := by simp [zfns]
  have mζi : L.ζi ∈ zfns L := by simp [zfns]
  have mζb : L.ζb ∈ zfns L := by simp [zfns]
  have mζbi : L.ζbi ∈ zfns L := by simp [zfns]
  have mG : L.GG ∈ zfns L := by simp [zfns]
  have mGi : L.GGi ∈ zfns L := by simp [zfns]
  have sum : ∀ {ι : Type} (s : Finset ι) (f : ι → A) o κ, (∀ i ∈ s, Lf o κ (f i)) → Lf o κ (∑ i ∈ s, f i) :=
    fun s f o κ hf => Finset.sum_induction f _ (fun _ _ => hS.add) (hS.zero o κ) hf
  have ioE : ∀ a : A, Lf n (8 * (r + 1) * n) a → Lf n (9 * (r + 1) * n) ((io a : SlopeTestRemainingChoices S A) e e') := fun a ha => by
    simp only [io, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · exact hS.mono le_rfl (by nlinarith) ha
    · exact hS.zero _ _
  unfold letterCol
  by_cases hp : l.plus
  · simp only [hp, if_true]
    fin_cases i
    · exact ioE _ laP
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      have hX : (st.frame : FrameData S A).l L l.pt =
          io (L.l0 l.pt + L.ζb * L.ζi * L.GGi * st.ee l.pt) := by
        show io (L.l0 l.pt) + io (L.ζb * L.ζi * L.GGi) * io (st.ee l.pt) = _
        rw [← M2.io_mul, ← M2.io_add]
      have hu : L.ζbi * L.GG * ((L.l0 l.pt + L.ζb * L.ζi * L.GGi * st.ee l.pt) * L.Ar l.pt + L.Br l.pt) =
          st.xi l.pt * bP L st l.pt := by
        unfold bP nP
        rw [hst.low l.pt p0, hst.tau]
        symm
        calc st.xi l.pt * (L.ζbi * (L.GG * st.x l.pt * (L.l0 l.pt + L.ζb * L.ζi * L.GGi * st.ee l.pt) * L.Ar l.pt +
              L.GG * st.x l.pt * L.Br l.pt)) = L.ζbi * (st.xi l.pt * (L.GG * (st.x l.pt *
              ((L.l0 l.pt + L.ζb * L.ζi * L.GGi * st.ee l.pt) * L.Ar l.pt + L.Br l.pt)))) := by
                rw [(xiz _ mζbi).left_comm]; congr 2; noncomm_ring
          _ = L.ζbi * (L.GG * (st.xi l.pt * (st.x l.pt *
              ((L.l0 l.pt + L.ζb * L.ζi * L.GGi * st.ee l.pt) * L.Ar l.pt + L.Br l.pt)))) := by
                rw [(xiz _ mG).left_comm]
          _ = _ := by rw [← mul_assoc (st.xi l.pt), hxx, one_mul, ← mul_assoc]
      have hz : L.ζbi * L.GG * (L.ζb * L.ζi * L.GGi) * (L.TT • L.ζbi) * L.Ar l.pt =
          (L.TT • L.ζbi) * aP L l.pt := by
        rw [s1p, aP, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, fnc L mζi mζbi, mul_assoc]
      have hLz : Lf 0 r (L.TT • L.ζbi) := by
        have e1 : L.Dbi * L.Drb = L.ζbi := by
          rw [LevelData.Dbi, mul_assoc, Drbi_Drb, mul_one]
        rw [← e1]
        exact hS.smul _ (hS.mono le_rfl (by simp) (hS.mul fDbi fDrb))
      exact colLift hst hS hn hX (fun Y => (xz _ mζbi Y).mul_right (xz _ mG Y))
        (fun Y => (comm_TP (x_site h Y) l.pt).1) (fun Y => (comm_TP (x_site h Y) l.pt).2)
        (fun Y => ((xz _ mζb Y).mul_right (xz _ mζi Y)).mul_right (xz _ mGi Y))
        (fun Y => (xz _ mζbi Y).smul_right L.TT) hu
        (hS.mono (by omega) (le_of_eq (by ring)) (hS.mul (hS.xi _ p0 hr) lbP))
        (by rw [s1p]; rfl) laP hz hLz ((hLS A S r L st w hL hst hAw).2.2 l.pt m0 m1) e e'
  · simp only [hp, Bool.false_eq_true, if_false]
    fin_cases i
    · exact ioE _ laM
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      have hfr0 : IsFrame L (st.frame : FrameData S A) :=
        Formalism.FourierDecayAlt.P.frame_of_admissible_word A S r L st [] hL hst ⟨List.nodup_nil, by simp, by simp, List.Pairwise.nil⟩
      have fm := Formalism.FourierDecayAlt.P.frame_adjoint_m A S r L (st.frame : FrameData S A) l.pt hL hfr0 hr p0 pm1
      have fm' : (io (st.QQ l.pt 0 1) : SlopeTestRemainingChoices S A) = io L.GG * io (st.x l.pt) * (st.frame : FrameData S A).m L l.pt := by
        have := fm
        simp only [Start.frame, lift0, Matrix.map_apply, one_mul, mul_one] at this
        exact this
      have hX : (st.frame : FrameData S A).m L l.pt = io (st.xi l.pt * L.GGi * st.QQ l.pt 0 1) := by
        have h1 : st.xi l.pt * L.GGi * L.GG * st.x l.pt = 1 := by
          rw [mul_assoc (st.xi l.pt), L.GGi_GG, mul_one, hxx]
        calc (st.frame : FrameData S A).m L l.pt
            = io (st.xi l.pt * L.GGi * L.GG * st.x l.pt) * (st.frame : FrameData S A).m L l.pt := by
              rw [h1]; show _ = Matrix.scalar (Ix S) (1 : A) * _; rw [map_one, one_mul]
          _ = _ := by
              rw [M2.io_mul (st.xi l.pt * L.GGi), fm', M2.io_mul, M2.io_mul, M2.io_mul]; simp only [mul_assoc]
      have hxG : Commute (st.xi l.pt) L.GG := xiz _ mG
      have hu : L.ζi * L.GG * (st.xi l.pt * L.GGi * st.QQ l.pt 0 1 * L.Avr l.pt + L.Bvr l.pt) =
          st.xi l.pt * bM L st l.pt := by
        unfold bM
        rw [hst.tau]
        calc L.ζi * L.GG * (st.xi l.pt * L.GGi * st.QQ l.pt 0 1 * L.Avr l.pt + L.Bvr l.pt)
            = L.ζi * ((L.GG * st.xi l.pt) * L.GGi * st.QQ l.pt 0 1 * L.Avr l.pt + L.GG * L.Bvr l.pt) := by
              noncomm_ring
          _ = L.ζi * (st.xi l.pt * (L.GG * L.GGi) * st.QQ l.pt 0 1 * L.Avr l.pt + L.GG * L.Bvr l.pt) := by
              rw [← hxG.eq]; noncomm_ring
          _ = L.ζi * (st.xi l.pt * st.QQ l.pt 0 1 * L.Avr l.pt + L.GG * (st.xi l.pt * st.x l.pt) * L.Bvr l.pt) := by
              rw [L.GG_GGi, hxx]; noncomm_ring
          _ = L.ζi * (st.xi l.pt * st.QQ l.pt 0 1 * L.Avr l.pt + (st.xi l.pt * L.GG) * st.x l.pt * L.Bvr l.pt) := by
              rw [hxG.eq]; noncomm_ring
          _ = st.xi l.pt * (L.ζi * (st.QQ l.pt 0 1 * L.Avr l.pt + L.GG * st.x l.pt * L.Bvr l.pt)) := by
              rw [(xiz _ mζi).left_comm]; congr 1; noncomm_ring
      have hz : L.ζi * L.GG * (L.ζ * L.ζbi * L.GGi) * (L.TT • L.ζi) * L.Avr l.pt =
          (L.TT • L.ζi) * aM L l.pt := by
        rw [s1m, aM, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, fnc L mζbi mζi, mul_assoc]
      have hLz : Lf 0 r (L.TT • L.ζi) := by
        have e1 : L.Di * L.Dr = L.ζi := by
          rw [LevelData.Di, mul_assoc, Dri_Dr, mul_one]
        rw [← e1]
        exact hS.smul _ (hS.mono le_rfl (by simp) (hS.mul fDi fDr))
      exact colLift hst hS hn hX (fun Y => (xz _ mζi Y).mul_right (xz _ mG Y))
        (fun Y => (comm_TM (x_site h Y) l.pt).1) (fun Y => (comm_TM (x_site h Y) l.pt).2)
        (fun Y => ((xz _ mζ Y).mul_right (xz _ mζbi Y)).mul_right (xz _ mGi Y))
        (fun Y => (xz _ mζi Y).smul_right L.TT) hu
        (hS.mono (by omega) (le_of_eq (by ring)) (hS.mul (hS.xi _ p0 hr) lbM))
        (by rw [s1m]; rfl) laM hz hLz (hMS A S r L st w hL hst hAw l.pt m0 hr mm1) e e'
end Formalism.FourierDecayAlt.P.TLA.ColumnLift

-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.plusL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:13:56.552039+00:00
-- url     : https://prove2.me/submissions/ae8400e5-b6b4-4c18-8c58-f836b67a468d

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_6e.hex_af.Thm_Formalism_FourierDecayAlt_P_Fr6_core2
import Theorems.hex_0b.hex_c8.Thm_Formalism_FourierDecayAlt_P_Fr6_rel1
import Theorems.hex_18.hex_0e.Thm_Formalism_FourierDecayAlt_P_Fr6_rel3
import Theorems.hex_73.hex_59.Thm_Formalism_FourierDecayAlt_P_Fr6_conj_abs
import Theorems.hex_0d.hex_ff.Thm_Formalism_FourierDecayAlt_P_Fr6_L_mat
import Theorems.hex_b3.hex_36.Thm_Formalism_FourierDecayAlt_P_Fr6_commute_of_conj_alt
import Theorems.hex_e5.hex_46.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_mul
import Theorems.hex_d6.hex_71.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_add
import Theorems.hex_ae.hex_a8.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_sub
import Theorems.hex_87.hex_26.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_neg
import Theorems.hex_a3.hex_55.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_smul
import Theorems.hex_8a.hex_0e.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_one
import Theorems.hex_c9.hex_fa.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_zero
import Theorems.hex_79.hex_0f.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_io
import Theorems.hex_de.hex_d2.Thm_Formalism_FourierDecayAlt_P_Fr6_fr2
import Theorems.hex_c2.hex_1c.Thm_Formalism_FourierDecayAlt_P_Fr6_ins_dd
import Theorems.hex_6a.hex_5a.Thm_Formalism_FourierDecayAlt_P_Fr6_t21_after_rmatrix
import Theorems.hex_04.hex_da.Thm_Formalism_FourierDecayAlt_P_Fr6_ins_affine
import Theorems.hex_79.hex_40.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_a__w_7085f4857513
import Theorems.hex_9e.hex_bd.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_a__i_c4e77491048e
import Theorems.hex_e7.hex_1c.Thm_Formalism_FourierDecayAlt_P_Fr6_zeta_GG_identity
import Theorems.hex_86.hex_80.Thm_Formalism_FourierDecayAlt_P_Fr6_a_l0zi
import Theorems.hex_7e.hex_63.Thm_Formalism_FourierDecayAlt_P_Fr6_l0_conj_zeta_GG
import Theorems.hex_9f.hex_55.Thm_Formalism_FourierDecayAlt_P_Fr6_a_l0G
import Theorems.hex_8c.hex_f1.Thm_Formalism_FourierDecayAlt_P_Fr6_l0_linear_in_Y
import Theorems.hex_8f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr6_io_mul
import Theorems.hex_ab.hex_c7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_i_a463cf438c72
import Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
import Theorems.hex_49.hex_82.Thm_Formalism_FourierDecayAlt_P_Fr6_mG
import Theorems.hex_35.hex_6d.Thm_Formalism_FourierDecayAlt_P_Fr6_T_fn
import Theorems.hex_6f.hex_01.Thm_Formalism_FourierDecayAlt_P_Fr6_frame_x_commute
import Theorems.hex_76.hex_59.Thm_Formalism_FourierDecayAlt_P_Fr6_frame_x_inv_mul_x
import Theorems.hex_31.hex_6f.Thm_Formalism_FourierDecayAlt_P_Fr6_frame_core
import Theorems.hex_a9.hex_70.Thm_Formalism_FourierDecayAlt_P_Fr6_free_P
import Theorems.hex_4c.hex_b9.Thm_Formalism_FourierDecayAlt_P_Fr6_io_add
import Theorems.hex_d4.hex_ea.Thm_Formalism_FourierDecayAlt_P_Fr6_io_sub
import Theorems.hex_26.hex_78.Thm_Formalism_FourierDecayAlt_P_Fr6_io_one
import Theorems.hex_e9.hex_ca.Thm_Formalism_FourierDecayAlt_P_Fr6_io_smul
import Theorems.hex_4b.hex_37.Thm_Formalism_FourierDecayAlt_P_Fr6_fnC
import Theorems.hex_b4.hex_37.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_fn
import Theorems.hex_8f.hex_38.Thm_Formalism_FourierDecayAlt_P_Fr6_kap_fn
import Theorems.hex_75.hex_51.Thm_Formalism_FourierDecayAlt_P_Fr6_bet_fn
import Theorems.hex_94.hex_65.Thm_Formalism_FourierDecayAlt_P_Fr6_embed_lowering_constant
import Theorems.hex_17.hex_52.Thm_Formalism_FourierDecayAlt_P_Wd1_ins_mul
import Theorems.hex_93.hex_6a.Thm_Formalism_FourierDecayAlt_P_Wd2_io_smul
import Theorems.hex_ad.hex_d4.Thm_Formalism_FourierDecayAlt_P_Wd3_ins_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.Fr6
theorem _root_.solution : PlusL := by
  intro A S _ _ _ _ _ _ r L f a Ya ⟨_, hf, hfree, _, hYa, hYa1, _⟩ Y ⟨hY, hD0, hD⟩ ⟨hY1, _, _⟩
  have hD0 : Y - Ya ≠ 0 := hD0
  have hD1 : Y - Ya - 1 ≠ 0 := sub_ne_zero.mpr hD
  have hD0' : Ya - Y ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hD0
  have hYr := hf.inv_reg hY
  have hYar := hf.inv_reg hYa
  have hP := free_P (L := L) hfree Ya
  have hFf : FreeOf a f.F := hfree.2.2.1
  have hxf := hfree.2.2.2.2.1
  have hxif := hfree.2.2.2.2.2.1
  have hef := hfree.2.2.2.2.2.2.2.2
  have hTf : FreeOf a (io L.GG * f.x Y) := fr_mul (fr_io a _) (hxf Y)
  have hκf : FreeOf a (kapL L : SlopeTestRemainingChoices S A) := fr_io a _
  have hddf : FreeOf a (f.DD Y Ya) := fr_smul _ (fr_sub (hef Y) (hef Ya))

  have he : f.ee Y = f.ee Ya + (Y - Ya) • f.DD Y Ya := by
    simp [FrameData.DD, smul_smul, mul_inv_cancel₀ hD0]
  have hl0 : (io (L.l0 Y) : SlopeTestRemainingChoices S A) = io (L.l0 Ya) - (Y - Ya) • io (L.ζb * L.GGi) := by
    rw [← io_smul, ← io_sub, ← l0_linear_in_Y]
  have hlη : f.l L Y = f.l L Ya + (Y - Ya) • (-io (L.ζb * L.GGi) + kapL L * f.DD Y Ya) := by
    unfold FrameData.l
    rw [hl0, he]
    ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))
  have hlη' : f.l L Ya = f.l L Y + (Ya - Y) • (-io (L.ζb * L.GGi) + kapL L * f.DD Y Ya) := by
    rw [hlη]
    ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))
  have hdd_fn : ∀ g ∈ zfns L, Commute (f.DD Y Ya) (io g) := fun g hg =>
    ((hf.ee_fn Y g hg).sub_left (hf.ee_fn Ya g hg)).smul_left _

  have hs := hf.frame_l Y hY hY1
  have hsa := hf.frame_l Ya hYa hYa1
  have r1 := core2 (Y - Ya) f.F f.Fi (io L.GG * f.x Y) (f.l L Ya) (f.l L Y) hf.F_Fi
    (by rw [← hs]; exact frame_core hf hYr hYa hYa1)
  have r2 := core2 (Ya - Y) f.F f.Fi (io L.GG * f.x Ya) (f.l L Y) (f.l L Ya) hf.F_Fi
    (by rw [← hsa]; exact frame_core hf hYar hY hY1)
  have c1 := rel1 hD0 _ _ _ _ hlη r1
  have c2 := rel1 hD0' _ _ _ _ hlη' r2
  have r3 := commute_of_conj_alt f.F f.Fi (f.TT Y 1 0) (f.TT Ya 1 0) _ _ hf.F_Fi hs hsa (hf.lowerLeftEntry_commute Y hYr Ya hYar).eq
  have c3 := rel3 _ _ _ _ _ _ _ c1 c2 r3 (frame_x_commute hf Y Ya) (frame_x_inv_mul_x hf hY) (frame_x_inv_mul_x hf hYa)
  have hGi : (io L.GGi : SlopeTestRemainingChoices S A) * io L.GG = 1 := by rw [← io_mul, L.GGi_GG, io_one]
  have hlx : (io (L.l0 Y) : SlopeTestRemainingChoices S A) * f.x Ya = f.x Ya * io (L.l0 Y) := by
    rw [embed_lowering_constant]
    exact (((hf.x_nab Ya).neg_right).sub_right
      (Commute.smul_right (show Commute _ _ from (fnC L (hf.x_fn Ya)).2.1) _)).eq.symm
  have hconj := conj_abs (io L.GG) (io L.GGi) (f.x Ya) (f.xi Ya) (kapL L) (io (L.ζ * L.ζbi * L.GG)) (io (L.l0 Y))
    (io (L.ζb * L.GGi)) (f.ee Y) (f.DD Y Ya) c2
    (by rw [← io_sub, ← io_mul, ← io_mul, a_l0G]) (kap_fn L _ (mG L)).eq (hf.ee_fn Y _ (mG L)).eq hGi hlx
    (fnC L (hf.x_fn Ya)).2.1.symm (fnC L (hf.x_fn Ya)).1.symm
    (by unfold kapL; rw [← io_mul, a_κi, io_one]) (hf.x_xi Ya hYa).2
  have key := L_mat (Y - Ya) hD0 hD1 (io L.ζi) (io L.ζbi) (io L.GG) (io (L.ζb * L.GGi)) (kapL L) (io (L.l0 Ya))
    (io (L.l0 Y)) (f.ee Ya) (f.ee Y) (f.DD Y Ya) (tz L) (f.x Ya) (f.xi Ya) (f.l L Ya) (f.l L Y)
    (-io (L.ζb * L.GGi) + kapL L * f.DD Y Ya) f.F (f.TT Y 1 1) (f.TT Y 1 0) (io L.GG * f.x Y)
    hl0 he rfl rfl rfl (hf.frame_τ Y hYr) hs (T_fn hf Y (mζi L))
    (by rw [← mul_assoc, T_fn hf Y (mζbi L), mul_assoc, T_fn hf Y (mG L), ← mul_assoc])
    c1 c3 hconj
    (by rw [← io_mul, a_l0zi, io_add, io_mul, io_mul])
    (bet_fn L _ (mζi L)).eq (kap_fn L _ (mζi L)).eq (hf.ee_fn Ya _ (mζi L)).eq (hdd_fn _ (mζi L)).eq
    (fnC L (fn_fn L (mζi L))).2.2.2.symm
    (by unfold kapL; rw [← io_mul, ← io_mul, a_κw])
    (by unfold kapL tz; rw [← io_mul, ← io_add, zeta_GG_identity])
    (by rw [← io_mul, ← io_mul, l0_conj_zeta_GG, io_mul, io_mul, io_sub])
    (fnC L (bet_fn L)).2.2.1 (fnC L (kap_fn L)).2.2.1 (fnC L (hf.ee_fn Ya)).2.2.1 (fnC L hdd_fn).2.2.1
  have hLm : FreeOf2 a !![io (L.l0 Y) + kapL L * (f.ee Y - f.DD Y Ya + tz L), kapL L * (-((Y - Ya)⁻¹ • 1)); 0,
      io (L.l0 Y) + kapL L * (f.xi Ya * f.ee Y * f.x Ya)] :=
    fr2 (fr_add (fr_io a _) (fr_mul hκf (fr_add (fr_sub (hef Y) hddf) (fr_io a _))))
      (fr_mul hκf (fr_neg (fr_smul _ (fr_one a)))) (fr_zero a)
      (fr_add (fr_io a _) (fr_mul hκf (fr_mul (fr_mul (hxif Ya) (hef Y)) (hxf Ya))))
  have key2 := congrArg (ins a) key
  rw [Wd1.ins_mul a _ _ hP, Wd1.ins_mul a _ _ (fr2 hFf (fr_zero a) (fr_zero a) hFf), ins_dd,
    Wd1.ins_mul a _ _ (fr2 hTf (fr_zero a) (fr_zero a) hTf), ins_dd,
    Wd1.ins_mul a _ _ (fr2 (fr_smul _ (fr_one a)) (fr_zero a) (fr_zero a) (fr_one a)),
    Wd1.ins_mul a _ _ hLm, Wd1.ins_mul a _ _ hP, ins_dd, ← t21_after_rmatrix a _ (hfree.2.1 Y),
    ← ins_affine a _ _ _ _ _ hκf] at key2
  have hl' : (f.plus L a Ya).l L Y = io (L.l0 Y) + kapL L * ins a !![f.ee Y - f.DD Y Ya + tz L,
      -((Y - Ya)⁻¹ • 1); 0, f.xi Ya * f.ee Y * f.x Ya] := rfl
  rw [hl']
  simp only [FrameData.plus]
  rw [mul_assoc, key2]
  simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.Fr6

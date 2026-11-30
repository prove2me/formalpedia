-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.plusTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:00:03.249136+00:00
-- url     : https://prove2.me/submissions/d632a64b-9493-4878-8a18-648e8956f883

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_7f.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr6_tau_mat
import Theorems.hex_e5.hex_46.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_mul
import Theorems.hex_a3.hex_55.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_smul
import Theorems.hex_8a.hex_0e.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_one
import Theorems.hex_c9.hex_fa.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_zero
import Theorems.hex_79.hex_0f.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_io
import Theorems.hex_de.hex_d2.Thm_Formalism_FourierDecayAlt_P_Fr6_fr2
import Theorems.hex_c2.hex_1c.Thm_Formalism_FourierDecayAlt_P_Fr6_ins_dd
import Theorems.hex_fb.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr6_tau_after_rmatrix
import Theorems.hex_ab.hex_c7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_i_a463cf438c72
import Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
import Theorems.hex_49.hex_82.Thm_Formalism_FourierDecayAlt_P_Fr6_mG
import Theorems.hex_35.hex_6d.Thm_Formalism_FourierDecayAlt_P_Fr6_T_fn
import Theorems.hex_31.hex_6f.Thm_Formalism_FourierDecayAlt_P_Fr6_frame_core
import Theorems.hex_a9.hex_70.Thm_Formalism_FourierDecayAlt_P_Fr6_free_P
import Theorems.hex_17.hex_52.Thm_Formalism_FourierDecayAlt_P_Wd1_ins_mul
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
theorem _root_.solution : PlusTau := by
  intro A S _ _ _ _ _ _ r L f a Ya ⟨_, hf, hfree, _, hYa, hYa1, _⟩ Y ⟨hY, hD⟩
  have hD1 : Y - Ya - 1 ≠ 0 := sub_ne_zero.mpr hD
  have hP := free_P (L := L) hfree Ya
  have hFf : FreeOf a f.F := hfree.2.2.1
  have hTf : FreeOf a (io L.GG * f.x Y) := fr_mul (fr_io a _) (hfree.2.2.2.2.1 Y)
  have key := tau_mat (Y - Ya) hD1 (io L.ζi) (io L.ζbi) (io L.GG) (f.l L Ya) f.F (f.TT Y 1 1) (f.TT Y 1 0)
    (io L.GG * f.x Y) (hf.frame_τ Y hY) (T_fn hf Y (mζi L))
    (by rw [← mul_assoc, T_fn hf Y (mζbi L), mul_assoc, T_fn hf Y (mG L), ← mul_assoc])
    (frame_core hf hY hYa hYa1)
  have key2 := congrArg (ins a) key
  rw [Wd1.ins_mul a _ _ hP, Wd1.ins_mul a _ _ (fr2 hFf (fr_zero a) (fr_zero a) hFf), ins_dd,
    Wd1.ins_mul a _ _ (fr2 hTf (fr_zero a) (fr_zero a) hTf), ins_dd,
    Wd1.ins_mul a _ _ (fr2 (fr_smul _ (fr_one a)) (fr_zero a) (fr_zero a) (fr_one a)),
    Wd1.ins_mul a _ _ hP, ins_dd, ← tau_after_rmatrix a _ (hfree.2.1 Y)] at key2
  simp only [FrameData.plus]
  rw [mul_assoc, key2]
  simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.Fr6

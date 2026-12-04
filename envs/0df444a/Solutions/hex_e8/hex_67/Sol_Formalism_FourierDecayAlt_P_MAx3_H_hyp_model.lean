-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.H.hyp_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:55:49.722402+00:00
-- url     : https://prove2.me/submissions/ea270868-72f2-47e4-833c-57f35d34c66e

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_ad.hex_85.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDr
import Theorems.hex_94.hex_fa.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDri
import Theorems.hex_77.hex_2d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDrb
import Theorems.hex_20.hex_8c.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDrbi
import Theorems.hex_63.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDi
import Theorems.hex_b6.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDbi
import Theorems.hex_28.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cl_comm
import Theorems.hex_a8.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDr
import Theorems.hex_1b.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDri
import Theorems.hex_42.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDrb
import Theorems.hex_60.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDrbi
import Theorems.hex_fe.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_cl_comm
import Theorems.hex_55.hex_a0.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_hat__bi_eaeaeec6d0ad
import Theorems.hex_e1.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDi
import Theorems.hex_0f.hex_94.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDbi
import Theorems.hex_3a.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_H_hyp_closure
import Theorems.hex_96.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx3_H_sc_memDG
import Theorems.hex_26.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_kap_comm_DG
import Theorems.hex_5d.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_H_SS_comm_SC
import Theorems.hex_30.hex_80.Thm_Formalism_FourierDecayAlt_P_MAx3_H_DSC
import Theorems.hex_4c.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_H_hatDG
import Theorems.hex_2a.hex_cb.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_hat__i_f742ed342191
import Theorems.hex_da.hex_42.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_i_21dbfdb81531
import Theorems.hex_bb.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_bi_3f357918d12e
import Theorems.hex_ef.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_H_drb_eq
import Theorems.hex_42.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDD
import Theorems.hex_03.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDbD
import Theorems.hex_a4.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_gen_DD_A
import Theorems.hex_b0.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx3_H_gen_DD_R
import Theorems.hex_f8.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx3_H_gen_DbD_A
import Theorems.hex_9a.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx3_H_gen_DbD_R
import Theorems.hex_6a.hex_5d.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_gen__i_R_d9ec75490f4a
import Theorems.hex_6d.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_H_SSs_comm_SC
import Theorems.hex_7c.hex_22.Thm_Formalism_FourierDecayAlt_P_MAx3_H_ruleSS_SS
import Theorems.hex_fa.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_H_starSSn_eq
import Theorems.hex_77.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_H_ruleSS_SSs
import Theorems.hex_ed.hex_74.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m_bi_d56c9be81408
import Theorems.hex_7d.hex_64.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m_i_b8c0bb40777f
import Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
import Theorems.hex_ab.hex_c7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_i_a463cf438c72
import Theorems.hex_b8.hex_76.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_bi_189708a67289
import Theorems.hex_99.hex_c8.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_i_b966c50babe5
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.H
theorem _root_.solution : Hyp L (Submonoid.closure (bddSet P L)) := by
  have gen : ∀ {x}, x ∈ bddSet P L → x ∈ Submonoid.closure (bddSet P L) := fun h => Submonoid.subset_closure h
  have mDD : L.D * L.Dbi ∈ bddSet P L := Or.inl (Or.inl (Or.inl (by simp)))
  have mDbD : L.Db * L.Di ∈ bddSet P L := Or.inl (Or.inl (Or.inl (by simp)))
  have mζi : L.ζi ∈ bddSet P L := Or.inl (Or.inl (Or.inl (by simp)))
  have mζbi : L.ζbi ∈ bddSet P L := Or.inl (Or.inl (Or.inl (by simp)))
  have hdrb : L.Drb * L.Di ∈ Submonoid.closure (bddSet P L) := by
    rw [drb_eq]; exact Submonoid.mul_mem _ (gen mDbD) (gen mζbi)
  obtain ⟨-, hDi, -, hDbi⟩ := DSC hL
  have DiDG : L.Di ∈ DG P := by obtain ⟨w, hw⟩ := hDi; rw [← hw]; exact sc_memDG P w
  have DbiDG : L.Dbi ∈ DG P := by obtain ⟨w, hw⟩ := hDbi; rw [← hw]; exact sc_memDG P w
  have ssc : ∀ i, L.Drb * L.Dri * SS P (DQ P) i * L.Di = L.Di * (L.Drb * L.Dri * SS P (DQ P) i) ∧
      L.Drb * L.Dri * SS P (DQ P) i * L.Dbi = L.Dbi * (L.Drb * L.Dri * SS P (DQ P) i) := by
    intro i
    have c1 : L.Drb * L.Dri * L.Di = L.Di * (L.Drb * L.Dri) :=
      Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (Subring.mul_mem _ (memDrb L) (memDri L)) (memDi L)
    have c2 : L.Drb * L.Dri * L.Dbi = L.Dbi * (L.Drb * L.Dri) :=
      Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (Subring.mul_mem _ (memDrb L) (memDri L)) (memDbi L)
    exact ⟨by rw [mul_assoc, SS_comm_SC P i hDi, ← mul_assoc, c1, mul_assoc],
      by rw [mul_assoc, SS_comm_SC P i hDbi, ← mul_assoc, c2, mul_assoc]⟩
  have sssc : ∀ i, star (L.Drb * L.Dri * SS P (DQ P) i) * L.Di = L.Di * star (L.Drb * L.Dri * SS P (DQ P) i) ∧
      star (L.Drb * L.Dri * SS P (DQ P) i) * L.Dbi = L.Dbi * star (L.Drb * L.Dri * SS P (DQ P) i) := by
    intro i
    have c1 : L.Dr * L.Drbi * L.Di = L.Di * (L.Dr * L.Drbi) :=
      Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (Subring.mul_mem _ (memDr L) (memDrbi L)) (memDi L)
    have c2 : L.Dr * L.Drbi * L.Dbi = L.Dbi * (L.Dr * L.Drbi) :=
      Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (Subring.mul_mem _ (memDr L) (memDrbi L)) (memDbi L)
    rw [starSSn_eq hL hLaw]
    exact ⟨by rw [mul_assoc, c1, ← mul_assoc, SSs_comm_SC i hDi, mul_assoc],
      by rw [mul_assoc, c2, ← mul_assoc, SSs_comm_SC i hDbi, mul_assoc]⟩
  refine hyp_closure (bddSet P L) ?_ ?_ ?_ ?_ hdrb
  · rintro b ((((hb | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (memζi L) (memDi L)
      · exact Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (memζbi L) (memDi L)
      · exact Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (memDD L) (memDi L)
      · exact Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (memDbD L) (memDi L)
    · exact kap_comm_DG P f DiDG
    · exact (ssc i).1
    · exact (sssc i).1
  · rintro b ((((hb | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (memζi L) (memDbi L)
      · exact Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (memζbi L) (memDbi L)
      · exact Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (memDD L) (memDbi L)
      · exact Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (memDbD L) (memDbi L)
    · exact kap_comm_DG P f DbiDG
    · exact (ssc i).2
    · exact (sssc i).2
  · rintro b ((((hb | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨0, fun Y => by rw [add_zero]; exact (hat_ζi L Y).1⟩
      · exact ⟨0, fun Y => by rw [add_zero]; exact (hat_ζbi L Y).1.symm⟩
      · exact ⟨1, gen_DD_A L⟩
      · exact ⟨-1, gen_DbD_A L⟩
    · exact ⟨0, fun Y => by rw [add_zero]; exact (kap_comm_DG P f (hatDG hL Y).1).symm⟩
    · exact ⟨-1, fun Y => by rw [← sub_eq_add_neg]; exact (ruleSS_SS hL hLaw i (Finset.mem_Icc.2 (Set.mem_Icc.1 hi)) Y).1⟩
    · exact ⟨1, fun Y => (ruleSS_SSs hL hLaw i (Finset.mem_Icc.2 (Set.mem_Icc.1 hi)) Y).1⟩
  · rintro b ((((hb | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)) Y
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · refine ⟨0, _, ?_, gen_ζi_R L Y⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact gen mDbD
        · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (gen mζi) (gen mζbi)) (gen mDbD)
      · exact ⟨0, [], by simp, by rw [add_zero]; simpa using (hat_ζbi L Y).2.symm⟩
      · refine ⟨1, [(L.TT, L.D * L.Dbi * (L.Drb * L.Di), Y + 1)], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hx]; exact Submonoid.mul_mem _ (gen mDD) hdrb
        · rw [gen_DD_R]; simp
      · refine ⟨-1, [(-L.TT, L.Db * L.Di * (L.Drb * L.Di), Y + -1)], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hx]; exact Submonoid.mul_mem _ (gen mDbD) hdrb
        · rw [gen_DbD_R]; simp
    · exact ⟨0, [], by simp, by rw [add_zero]; simpa using (kap_comm_DG P f (hatDG hL Y).2).symm⟩
    · exact ⟨-1, [], by simp, by rw [← sub_eq_add_neg]; simpa using (ruleSS_SS hL hLaw i (Finset.mem_Icc.2 (Set.mem_Icc.1 hi)) Y).2⟩
    · exact ⟨1, [], by simp, by simpa using (ruleSS_SSs hL hLaw i (Finset.mem_Icc.2 (Set.mem_Icc.1 hi)) Y).2⟩
end Formalism.FourierDecayAlt.P.MAx3.H

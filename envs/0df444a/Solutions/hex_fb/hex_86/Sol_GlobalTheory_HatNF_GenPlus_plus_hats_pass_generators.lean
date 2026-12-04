-- Prove2me | solution 1 for GlobalTheory.HatNF.GenPlus.plus_hats_pass_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:49.82243+00:00
-- url     : https://prove2.me/submissions/cc341ecc-82bb-4d2b-919d-12a95910a1bd

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_cc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsPassGenerators
import Theorems.hex_0c.hex_8f.Thm_GlobalTheory_HatNF_GenPlus_mem_span
import Theorems.hex_44.hex_0c.Thm_GlobalTheory_HatNF_GenPlus_ahat_mem
import Theorems.hex_1b.hex_5d.Thm_GlobalTheory_HatNF_GenPlus_plusHatR_mem_hatLettersAllPoints
import Theorems.hex_95.hex_46.Thm_GlobalTheory_HatNF_GenPlus_kappa_comm
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_HatNF_GenPlus_ssn_rule
import Theorems.hex_38.hex_01.Thm_GlobalTheory_HatNF_GenPlus_star_ssn_rule
import Theorems.hex_ef.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_H_drb_eq
import Theorems.hex_a4.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_gen_DD_A
import Theorems.hex_b0.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx3_H_gen_DD_R
import Theorems.hex_f8.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx3_H_gen_DbD_A
import Theorems.hex_9a.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx3_H_gen_DbD_R
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ed.hex_74.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m_bi_d56c9be81408
import Theorems.hex_7d.hex_64.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m_i_b8c0bb40777f
import Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
import Theorems.hex_ab.hex_c7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_i_a463cf438c72
import Theorems.hex_b8.hex_76.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_bi_189708a67289
import Theorems.hex_99.hex_c8.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_i_b966c50babe5
import Theorems.hex_29.hex_7c.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_bi_ff10c4ded450
import Theorems.hex_02.hex_fc.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_i_e9f2f11151ee
import Theorems.hex_6a.hex_5d.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_gen__i_R_d9ec75490f4a
import Theorems.hex_55.hex_a0.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_hat__bi_eaeaeec6d0ad
import Theorems.hex_2a.hex_cb.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_hat__i_f742ed342191


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.GenPlus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.MAx3.H
namespace GlobalTheory.HatNF.GenPlus
theorem _root_.solution : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (d : Q.NFData P A), HatHyp d → ∀ b ∈ bset d, ∀ y : ℂ,
      d.L.Ahat y * b ∈ nfSpan d (hats d.L) 0 0 1 ∧ d.L.R0 y * b ∈ nfSpan d (hats d.L) 0 0 1 := by
  intro P A _ _ _ _ d h b hb y
  have gen : ∀ {x}, x ∈ bset d → x ∈ bmon d := fun h => Submonoid.subset_closure h
  have mDD : d.L.D * d.L.Dbi ∈ bmon d := gen (Or.inl (Or.inl (Or.inl (by simp))))
  have mDbD : d.L.Db * d.L.Di ∈ bmon d := gen (Or.inl (Or.inl (Or.inl (by simp))))
  have mζi : d.L.ζi ∈ bmon d := gen (Or.inl (Or.inl (Or.inl (by simp))))
  have mζbi : d.L.ζbi ∈ bmon d := gen (Or.inl (Or.inl (Or.inl (by simp))))
  have hdrb : d.L.Drb * d.L.Di ∈ bmon d := by
    rw [drb_eq]; exact Submonoid.mul_mem _ mDbD mζbi
  have hbm := gen hb
  rcases hb with (((hb | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · refine ⟨by rw [(hat_ζi d.L y).1]; exact mem_span hbm (ahat_mem _), ?_⟩
      rw [gen_ζi_R]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact Submodule.add_mem _ (mem_span hbm (plusHatR_mem_hatLettersAllPoints _)) (Submodule.add_mem _
        (Submodule.smul_mem _ _ (mem_span mDbD (ahat_mem _)))
        (Submodule.smul_mem _ _ (mem_span (Submonoid.mul_mem _ (Submonoid.mul_mem _ mζi mζbi) mDbD) (ahat_mem _))))
    · exact ⟨by rw [← (hat_ζbi d.L y).1]; exact mem_span hbm (ahat_mem _),
        by rw [← (hat_ζbi d.L y).2]; exact mem_span hbm (plusHatR_mem_hatLettersAllPoints _)⟩
    · refine ⟨by rw [gen_DD_A]; exact mem_span hbm (ahat_mem _), ?_⟩
      rw [gen_DD_R]
      exact Submodule.add_mem _ (mem_span hbm (plusHatR_mem_hatLettersAllPoints _))
        (Submodule.smul_mem _ _ (mem_span (Submonoid.mul_mem _ mDD hdrb) (ahat_mem _)))
    · refine ⟨by rw [gen_DbD_A]; exact mem_span hbm (ahat_mem _), ?_⟩
      rw [gen_DbD_R]
      exact Submodule.add_mem _ (mem_span hbm (plusHatR_mem_hatLettersAllPoints _))
        (Submodule.smul_mem _ _ (mem_span (Submonoid.mul_mem _ mDbD hdrb) (ahat_mem _)))
  · exact ⟨by rw [← (kappa_comm h f y).1.eq]; exact mem_span hbm (ahat_mem _),
      by rw [← (kappa_comm h f y).2.eq]; exact mem_span hbm (plusHatR_mem_hatLettersAllPoints _)⟩
  · have hi' := Finset.mem_Icc.2 (Set.mem_Icc.1 hi)
    exact ⟨by rw [(ssn_rule h hi' y).1]; exact mem_span hbm (ahat_mem _),
      by rw [(ssn_rule h hi' y).2]; exact mem_span hbm (plusHatR_mem_hatLettersAllPoints _)⟩
  · have hi' := Finset.mem_Icc.2 (Set.mem_Icc.1 hi)
    exact ⟨by beta_reduce; rw [(star_ssn_rule h hi' y).1]; exact mem_span hbm (ahat_mem _),
      by beta_reduce; rw [(star_ssn_rule h hi' y).2]; exact mem_span hbm (plusHatR_mem_hatLettersAllPoints _)⟩
end GlobalTheory.HatNF.GenPlus

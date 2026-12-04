-- Prove2me | solution 1 for GlobalTheory.HatNF.GenPlus.star_fns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:51:09.048534+00:00
-- url     : https://prove2.me/submissions/3df0ee5e-774e-4072-94c5-2f6340258db8

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_cc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsPassGenerators
import Theorems.hex_9d.hex_60.Thm_GlobalTheory_HatNF_GenPlus_star_inv_eq
import Theorems.hex_6b.hex_cf.Thm_GlobalTheory_HatNF_GenPlus_star_GG
import Theorems.hex_fb.hex_06.Thm_GlobalTheory_HatNF_GenPlus_star_GGi
import Theorems.hex_41.hex_ec.Thm_Formalism_FourierDecayAlt_P_Fr3_star_GG
import Theorems.hex_89.hex_7d.Thm_Formalism_FourierDecayAlt_P_Fr3_star_GGi
import Theorems.hex_43.hex_15.Thm_Formalism_FourierDecayAlt_P_Fr5_star_GG
import Theorems.hex_b1.hex_37.Thm_Formalism_FourierDecayAlt_P_Fr5_star_GGi
import Theorems.hex_1d.hex_ef.Thm_Formalism_FourierDecayAlt_P_Fr8_star_GG
import Theorems.hex_a2.hex_01.Thm_Formalism_FourierDecayAlt_P_Fr8_star_GGi
import Theorems.hex_e3.hex_ec.Thm_Formalism_FourierDecayAlt_P_Fr9_star_GG
import Theorems.hex_8a.hex_c4.Thm_Formalism_FourierDecayAlt_P_Fr9_star_GGi
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_db.hex_ba.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_GG
import Theorems.hex_2e.hex_25.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_GGi
import Theorems.hex_fe.hex_02.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_c
import Theorems.hex_d8.hex_4b.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_cb
import Theorems.hex_11.hex_2e.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_cbi
import Theorems.hex_b2.hex_48.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_ci
import Theorems.hex_ec.hex_a8.Thm_P2M_Formalism_FourierDecayAlt_R_LevelData_inv_mem___78c8e7adc78b
import Theorems.hex_73.hex_7f.Thm_P2M_Formalism_FourierDecayAlt_R_LevelData_inv_mem__b_d9e4f796149b
import Theorems.hex_d3.hex_59.Thm_P2M_Formalism_FourierDecayAlt_R_LevelData_inv_mem__bi_b985a748edca
import Theorems.hex_e4.hex_a9.Thm_P2M_Formalism_FourierDecayAlt_R_LevelData_inv_mem__i_46b19cb3119f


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
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {P : M.Par} {d : Q.NFData P A}
variable [StarModule ℂ A]
namespace GlobalTheory.HatNF.GenPlus
theorem _root_.solution (h : HatHyp d) : ∀ x ∈ d.L.fns, star x ∈ d.L.fns := by
  have hG := star_GG h
  have hGi := star_GGi h
  obtain ⟨-, ⟨hz, -, -⟩, -, -, hc, hci, -⟩ := h
  have hzi : star d.L.ζi = d.L.ζbi := star_inv_eq hz d.L.ζ_ζi d.L.ζb_ζbi
  intro x hx
  simp only [LevelData.fns, Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl))
  · rw [hc]; exact d.L.inv_mem_cb l
  · rw [hci]; exact d.L.inv_mem_cbi l
  · rw [← hc, star_star]; exact d.L.inv_mem_c l
  · rw [← hci, star_star]; exact d.L.inv_mem_ci l
  · rw [hz]; exact d.L.inv_mem_ζb
  · rw [hzi]; exact d.L.inv_mem_ζbi
  · rw [← hz, star_star]; exact d.L.inv_mem_ζ
  · rw [← hzi, star_star]; exact d.L.inv_mem_ζi
  · rw [hG]; exact d.L.inv_mem_GG
  · rw [hGi]; exact d.L.inv_mem_GGi
end GlobalTheory.HatNF.GenPlus

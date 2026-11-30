-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.hs_polar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:23:48.058163+00:00
-- url     : https://prove2.me/submissions/4080480f-2533-442f-8507-41b7eb43f343

import Definitions.hex_24.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqZeroOfInPOfNoncompactRankZero
import Definitions.hex_d1.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_LieExponentialMajorantHolds
import Theorems.hex_91.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_re_trace_conj_diag
import Theorems.hex_a2.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_diag_mul__bb4cf23eb833
import Theorems.hex_c1.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_conj_herm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ce.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_hs_sub_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
theorem _root_.solution {g h κ V : Matrix (Fin n) (Fin n) ℂ} {l : Fin n → ℝ}
    (hV1 : star V * V = 1) (hk : star κ * κ = 1)
    (hgE : g = κ * (V * diagonal (fun i => (Real.exp (l i) : ℂ)) * star V))
    (hhg : h * g = 1) (htg : trace g = (n : ℂ)) (hth : trace h = (n : ℂ)) :
    S7.hs (g - 1) ≤ ∑ i, (Real.exp (2 * l i) + Real.exp (-(2 * l i)) - 2) := by
  set E := diagonal (fun i => (Real.exp (l i) : ℂ)) with hE
  have hgg : gᴴ * g = V * diagonal (fun i => ((Real.exp (l i) * Real.exp (l i) : ℝ) : ℂ)) * star V := by
    have e1 : gᴴ = V * E * star V * κᴴ := by
      rw [hgE, conjTranspose_mul, conj_herm]
    have hk' : κᴴ * κ = 1 := hk
    calc gᴴ * g = V * E * star V * (κᴴ * κ) * (V * E * star V) := by
          rw [e1, hgE]; simp only [Matrix.mul_assoc]
      _ = V * E * (star V * V) * E * star V := by
          rw [hk', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * (E * E) * star V := by rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE, diag_mul']
  set M := V * diagonal (fun i => ((Real.exp (-l i) * Real.exp (-l i) : ℝ) : ℂ)) * star V with hM
  have hgM : gᴴ * g * M = 1 := by
    have hdd : diagonal (fun i => ((Real.exp (l i) * Real.exp (l i) : ℝ) : ℂ)) *
        diagonal (fun i => ((Real.exp (-l i) * Real.exp (-l i) : ℝ) : ℂ)) = 1 := by
      rw [diag_mul', ← diagonal_one]; congr 1; funext i
      have : Real.exp (l i) * Real.exp (l i) * (Real.exp (-l i) * Real.exp (-l i)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
      rw [this]; simp
    rw [hgg, hM]
    calc V * diagonal (fun i => ((Real.exp (l i) * Real.exp (l i) : ℝ) : ℂ)) * star V *
          (V * diagonal (fun i => ((Real.exp (-l i) * Real.exp (-l i) : ℝ) : ℂ)) * star V)
        = V * diagonal (fun i => ((Real.exp (l i) * Real.exp (l i) : ℝ) : ℂ)) * (star V * V) *
          diagonal (fun i => ((Real.exp (-l i) * Real.exp (-l i) : ℝ) : ℂ)) * star V := by
          simp only [Matrix.mul_assoc]
      _ = V * star V := by rw [hV1, Matrix.mul_one, Matrix.mul_assoc V, hdd, Matrix.mul_one]
      _ = 1 := mul_eq_one_comm.mp hV1
  have hgh : g * h = 1 := mul_eq_one_comm.mp hhg
  have hhh : h * hᴴ = M := by
    have h1 : gᴴ * g * (h * hᴴ) = 1 := by
      calc gᴴ * g * (h * hᴴ) = gᴴ * (g * h) * hᴴ := by simp only [Matrix.mul_assoc]
        _ = (h * g)ᴴ := by rw [hgh, Matrix.mul_one, conjTranspose_mul]
        _ = 1 := by rw [hhg, conjTranspose_one]
    have h2 : M * (gᴴ * g) = 1 := mul_eq_one_comm.mp hgM
    calc h * hᴴ = M * (gᴴ * g) * (h * hᴴ) := by rw [h2, Matrix.one_mul]
      _ = M := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have hA := hs_sub_one g htg
  have hB := hs_sub_one h hth
  rw [hgg, re_trace_conj_diag hV1] at hA
  rw [trace_mul_comm, hhh, hM, re_trace_conj_diag hV1] at hB
  have hB0 : 0 ≤ S7.hs (h - 1) := by
    unfold S7.hs; positivity
  have hn : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
  have e2 : ∀ i, Real.exp (2 * l i) = Real.exp (l i) * Real.exp (l i) := fun i => by
    rw [← Real.exp_add]; ring_nf
  have e3 : ∀ i, Real.exp (-(2 * l i)) = Real.exp (-l i) * Real.exp (-l i) := fun i => by
    rw [← Real.exp_add]; ring_nf
  simp only [e2, e3]
  have : ∑ i, (Real.exp (l i) * Real.exp (l i) + Real.exp (-l i) * Real.exp (-l i) - 2) =
      (∑ i, Real.exp (l i) * Real.exp (l i) - n) + (∑ i, Real.exp (-l i) * Real.exp (-l i) - n) := by
    rw [hn, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this]
  linarith
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant

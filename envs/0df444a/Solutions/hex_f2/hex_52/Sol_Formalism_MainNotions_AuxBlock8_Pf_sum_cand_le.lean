-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.sum_cand_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:33:26.726512+00:00
-- url     : https://prove2.me/submissions/580fa227-0cf3-488e-9a4c-6bb9d727b457

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_42.hex_a0.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_candF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (K : Consts) :
    ∑ p ∈ candF D L K, Real.log p / p ≤ L.sc.x ^ (L.sc.eps / 3) * (2 + L.sc.x ^ (L.sc.eps / 3)) := by
  have hx : 0 < L.sc.x := lt_trans zero_lt_one L.sc.one_lt_alt
  have ht : 0 < L.sc.x ^ (L.sc.eps / 3) := by positivity
  set t := L.sc.x ^ (L.sc.eps / 3) with htdef
  have hX : L.sc.X' = Real.exp t := rfl
  set M := ⌈L.sc.X'⌉₊ with hM
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    rw [hM]
    exact (Nat.ceil_pos.mpr (by rw [hX]; exact Real.exp_pos t)).ne')
  have hlt : ∀ n ∈ Finset.range M, (n : ℝ) < Real.exp t := fun n hn => by
    rw [← hX]
    exact Nat.lt_ceil.mp (Finset.mem_range.mp hn)
  calc ∑ p ∈ candF D L K, Real.log p / p
      ≤ ∑ n ∈ Finset.range M, Real.log n / n := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => Finset.mem_range.mpr (mem_candF.mp hn).1)
          (fun n _ _ => div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n))
    _ ≤ ∑ n ∈ Finset.range M, t * (1 / (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · simp [h0]
        · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
          have hlog : Real.log n < t := (Real.log_lt_iff_lt_exp hn0).mpr (hlt n hn)
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right hlog.le (by positivity)
    _ = t * (harmonic (M - 1) : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        obtain ⟨k, hk⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, Finset.sum_range_succ']
        simp only [harmonic]
        push_cast
        simp
    _ ≤ t * (1 + Real.log (M - 1 : ℕ)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) ht.le
    _ ≤ t * (1 + t) := by
        refine mul_le_mul_of_nonneg_left ?_ ht.le
        have : Real.log ((M - 1 : ℕ) : ℝ) ≤ t := by
          rcases Nat.eq_zero_or_pos (M - 1) with h0 | hpos
          · rw [h0]
            simpa using ht.le
          · have h1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
            exact ((Real.log_lt_iff_lt_exp h1).mpr (hlt (M - 1) (Finset.mem_range.mpr (by omega)))).le
        linarith
    _ ≤ t * (2 + t) := by nlinarith
end Formalism.MainNotions.AuxBlock8.Pf

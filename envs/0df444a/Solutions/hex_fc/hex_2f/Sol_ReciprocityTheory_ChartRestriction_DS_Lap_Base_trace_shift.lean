-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.trace_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T14:33:07.518248+00:00
-- url     : https://prove2.me/submissions/fd8b0c2e-e2e0-4da6-80d3-e360dd6b843f

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_d3.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExistsCyclic
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6a.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_herm
import Theorems.hex_47.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_mul_apply
import Theorems.hex_d8.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_sq
import Theorems.hex_79.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_mem_lieN
import Theorems.hex_95.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_flipB_val
import Theorems.hex_bc.hex_22.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_mul_Hpk_apply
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants Finset
open scoped Matrix.Norms.Operator
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution (Ξ Y : Mat k r) (hsa : Hpk k r * Ξᴴ * Hpk k r = Ξ)
    (he : ∀ (a : Fin r) i, Ξ i (eI k r a) = if i = nxt k r a then 1 else 0)
    (hw : ∀ i j : Fin (2 * r + k + 1), r ≤ j.val → j.val < r + k → Ξ i j = 0)
    (hY : Y ∈ lieN (levF (levB k r)) (adjH (Hpk k r))) :
    trace (Ξ * Y) = ∑ a, (Y (eI k r a) (nxt k r a) - starRingEnd ℂ (Y (eI k r a) (nxt k r a))) := by
  obtain ⟨hY1, hY2⟩ := mem_lieN.mp hY
  have hY2' : Hpk k r * Yᴴ * Hpk k r = -Y := hY2
  let A : Mat k r := ∑ a : Fin r, Matrix.single (nxt k r a) (eI k r a) 1
  have hA : ∀ i j, A i j = ∑ a : Fin r, if nxt k r a = i ∧ eI k r a = j then 1 else 0 := by
    intro i j; simp [A, Matrix.sum_apply, Matrix.single_apply]
  have hAe : ∀ (a : Fin r) i, A i (eI k r a) = if i = nxt k r a then 1 else 0 := by
    intro a i
    rw [hA, Finset.sum_eq_single a]
    · simp [eq_comm]
    · intro b _ hb
      rw [if_neg]; rintro ⟨_, h⟩; exact hb (Fin.ext (by have := congrArg Fin.val h; exact this))
    · simp
  have hA0 : ∀ i j : Fin (2 * r + k + 1), r ≤ j.val → A i j = 0 := by
    intro i j hj
    rw [hA]; refine Finset.sum_eq_zero fun a _ => if_neg ?_
    rintro ⟨_, rfl⟩; have := a.isLt; simp [eI] at hj; omega
  have hA1 : ∀ i j : Fin (2 * r + k + 1), r ≤ i.val → i.val ≠ r + k → A i j = 0 := by
    intro i j h1 h2
    rw [hA]; refine Finset.sum_eq_zero fun a _ => if_neg ?_
    rintro ⟨rfl, _⟩
    unfold nxt at h1 h2; split_ifs at h1 h2 <;> simp at h1 h2; omega
  set R : Mat k r := Ξ - A - Hpk k r * Aᴴ * Hpk k r with hR
  have hH2 : ∀ X : Mat k r, Hpk k r * (Hpk k r * X) = X := fun X => by
    rw [← Matrix.mul_assoc, Hpk_sq, Matrix.one_mul]
  have hRsa : Hpk k r * Rᴴ * Hpk k r = R := by
    rw [hR, conjTranspose_sub, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Hpk_herm, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_mul, hsa, hH2, Matrix.mul_assoc A, Hpk_sq, Matrix.mul_one]
    abel
  have hRcol : ∀ i j : Fin (2 * r + k + 1), j.val < r + k → R i j = 0 := by
    intro i j hj
    have h3 : (Hpk k r * Aᴴ * Hpk k r) i j = 0 := by
      rw [mul_Hpk_apply, Hpk_mul_apply, conjTranspose_apply, hA1, star_zero, mul_zero, zero_mul]
      · rw [flipB_val]; split_ifs <;> omega
      · rw [flipB_val]; split_ifs <;> omega
    rw [hR, Matrix.sub_apply, Matrix.sub_apply, h3, sub_zero]
    by_cases h : j.val < r
    · have e : j = eI k r ⟨j.val, h⟩ := rfl
      rw [e, he, hAe, sub_self]
    · rw [hw i j (by omega) hj, hA0 i j (by omega), sub_self]
  have hRY : trace (R * Y) = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hi := i.isLt
    by_cases hj : j.val < r + k
    · rw [hRcol i j hj, zero_mul]
    · by_cases hi2 : r + k < i.val
      · rw [← hRsa, mul_Hpk_apply, Hpk_mul_apply, conjTranspose_apply, hRcol, star_zero, mul_zero,
          zero_mul, zero_mul]
        rw [flipB_val]; split_ifs <;> omega
      · rw [hY1 j i, mul_zero]
        unfold levB; split_ifs <;> omega
  have hAY : trace (A * Y) = ∑ a, Y (eI k r a) (nxt k r a) := by
    simp only [A, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_single_mul, smul_eq_mul,
      one_mul]
  have hHY : Hpk k r * Y * Hpk k r = -Yᴴ := by
    have := congrArg conjTranspose hY2'
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Hpk_herm,
      ← Matrix.mul_assoc, conjTranspose_neg] at this
  have hA2 : trace (Hpk k r * Aᴴ * Hpk k r * Y) = -star (trace (A * Y)) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hHY,
      Matrix.mul_neg, Matrix.trace_neg, ← conjTranspose_mul, Matrix.trace_conjTranspose,
      Matrix.trace_mul_comm]
  have : Ξ = R + A + Hpk k r * Aᴴ * Hpk k r := by rw [hR]; abel
  rw [this, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, hRY, hA2, hAY,
    zero_add, Finset.sum_sub_distrib, star_sum, sub_eq_add_neg]
  rfl
end ReciprocityTheory.ChartRestriction.DS.Lap.Base

-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.raising_casimirPower_commutator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:58.915821+00:00
-- url     : https://prove2.me/submissions/5219c695-cacc-430f-aec9-0958268ee1c2

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
import Theorems.hex_00.hex_7e.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_zero
import Theorems.hex_e7.hex_9c.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_succ_apply
import Theorems.hex_2f.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_commutation_relation_apply
import Theorems.hex_1d.hex_6f.Thm_Formalism_MainNotions_G_GLWeightTheory_raising_to_column_commute
import Theorems.hex_4f.hex_be.Thm_Formalism_MainNotions_G_GLWeightTheory_projector_recursion_lower
import Theorems.hex_94.hex_fc.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_comm_lower_apply
import Theorems.hex_50.hex_a8.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_comm_diagonal_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) (c j : Fin n) (hj : j < c) (q : ℕ) :
    ∀ (s : ℕ) (y : V), ProjectorRecursionProperty E c s y →
      E j c (casimirPower E c (Iio c) q y) = casimirPower E c (Iio c) q (E j c y) +
        ((q : K) * (2 * (s : K) + (c.val : K) + (q : K))) • casimirPower E c (Iio c) (q - 1) (E j c y) := by
  induction q with
  | zero =>
    intro s y _
    simp [casimirPowerW_zero]
  | succ q ih =>
    intro s y hy
    have hPj : ProjectorRecursionProperty E c (s + 1) (E j c y) := projector_recursion_lower hE c j hj s y hy
    have hterm : ∀ i ∈ Iio c, E j c (E c i (casimirPower E c (Iio c) q (E i c y))) =
        E c i (casimirPower E c (Iio c) q (E i c (E j c y))) +
        ((q : K) * (2 * ((s + 1 : ℕ) : K) + (c.val : K) + (q : K))) •
          E c i (casimirPower E c (Iio c) (q - 1) (E i c (E j c y))) +
        casimirPower E c (Iio c) q (E j i (E i c y)) -
        (if i = j then casimirPower E c (Iio c) q (E c c (E j c y)) else 0) := by
      intro i hi
      have hi' : i < c := Finset.mem_Iio.mp hi
      rw [gl_commutation_relation_apply hE j c c i, if_pos rfl, ih (s + 1) (E i c y) (projector_recursion_lower hE c i hi' s y hy),
        ← raising_to_column_commute hE c i j hi' hj y, map_add, map_smul, casimirPowerW_comm_lower_apply hE c j i hj hi' q]
      split_ifs with h
      · subst h
        rw [casimirPowerW_comm_diagonal_apply hE c q]
      · rfl
    have hW : ((q : K) * (2 * ((s + 1 : ℕ) : K) + (c.val : K) + (q : K))) •
        ∑ i ∈ Iio c, E c i (casimirPower E c (Iio c) (q - 1) (E i c (E j c y))) =
        ((q : K) * (2 * ((s + 1 : ℕ) : K) + (c.val : K) + (q : K))) • casimirPower E c (Iio c) q (E j c y) := by
      rcases q with _ | q'
      · simp
      · rw [Nat.add_sub_cancel, ← casimirPowerW_succ_apply]
    have key : (q : K) * (2 * ((s + 1 : ℕ) : K) + (c.val : K) + (q : K)) + ((s : K) + (c.val : K)) -
        -((s + 1 : ℕ) : K) = ((q + 1 : ℕ) : K) * (2 * (s : K) + (c.val : K) + ((q + 1 : ℕ) : K)) := by
      push_cast
      ring
    rw [casimirPowerW_succ_apply E c (Iio c) q y, map_sum (E j c), Finset.sum_congr rfl hterm,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, hW,
      ← map_sum (casimirPower E c (Iio c) q), hy.2 j hj, map_smul (casimirPower E c (Iio c) q), Finset.sum_ite_eq',
      if_pos (Finset.mem_Iio.mpr hj), hPj.1, map_smul (casimirPower E c (Iio c) q),
      ← casimirPowerW_succ_apply E c (Iio c) q (E j c y), Nat.add_sub_cancel, ← key]
    simp only [add_smul, sub_smul]
    abel
end Formalism.MainNotions.G.GLWeightTheory

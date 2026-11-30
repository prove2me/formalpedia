-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.AcycPf.simplex_pair_second_face_cone_succ_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:35:23.885841+00:00
-- url     : https://prove2.me/submissions/f6237a6c-e2ae-41a6-8e56-f7099c91d744

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
import Theorems.hex_78.hex_f8.Thm_LateralTheory_EtaleFoundations_AcycPf_cone_zero
import Theorems.hex_e4.hex_b1.Thm_LateralTheory_EtaleFoundations_AcycPf_cone_succ
import Theorems.hex_9d.hex_08.Thm_LateralTheory_EtaleFoundations_AcycPf_vertex_zero_apply
import Theorems.hex_39.hex_77.Thm_P2M_LateralTheory_EtaleFoundations_AcycPf__0_cone_7dadf20e28f9
import Theorems.hex_9f.hex_6e.Thm_P2M_LateralTheory_EtaleFoundations_AcycPf__succ_cone_353ac3845667
import Theorems.hex_3c.hex_ae.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_second_face_succ_alternating_sum
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


attribute [local simp] LateralTheory.EtaleFoundations.AcycPf.cone_zero
attribute [local simp] LateralTheory.EtaleFoundations.AcycPf.cone_succ
attribute [local simp] LateralTheory.EtaleFoundations.AcycPf.vertex_zero_apply

set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf
namespace LateralTheory.EtaleFoundations.AcycPf
theorem _root_.solution {N p r : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk (r + 1) ⟶ SimplexCategory.mk N) :
    Pr.d₂ (⟨p, r + 1 + 1, a, cone b⟩ : Pr N) = X p (r + 1) a b - ∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • X p (r + 1) a (cone (SimplexCategory.δ i ≫ b)) := by
  rw [simplex_pair_second_face_succ_alternating_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, δ0_cone, δsucc_cone, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg]
end LateralTheory.EtaleFoundations.AcycPf

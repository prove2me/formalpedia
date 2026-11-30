-- Prove2me | solution 1 for LateralTheory.E.LeafQuotEtPf.bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:56:44.617468+00:00
-- url     : https://prove2.me/submissions/238a2ed2-ab47-4f48-a38f-7084bb4d01d5

import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
import Definitions.hex_87.hex_0f.Def_Development_EtaleCohomology_EtaleSheaves_LeafQuotEtPf
import Theorems.hex_b8.hex_e3.Thm_LateralTheory_E_LeafQuotEtPf_sub_C_mem
import Theorems.hex_3d.hex_6f.Thm_LateralTheory_E_LeafQuotEtPf_ideal_zero_le_ker_constant_coeff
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



set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafQuotEtPf
namespace LateralTheory.E.LeafQuotEtPf
theorem _root_.solution (d : ℕ) (C : Type) [CommRing C] :
    Function.Bijective ((Ideal.Quotient.mk (J0 d C)).comp MvPolynomial.C) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    have h := ideal_zero_le_ker_constant_coeff (Ideal.Quotient.eq_zero_iff_mem.mp hc)
    simpa using h
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨MvPolynomial.constantCoeff p, ?_⟩
    simp only [RingHom.comp_apply]
    rw [Ideal.Quotient.eq]
    have := (J0 d C).neg_mem (sub_C_mem p)
    simpa using this
end LateralTheory.E.LeafQuotEtPf

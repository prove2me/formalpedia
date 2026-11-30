-- Prove2me | solution 1 for LateralTheory.E.LeafRoofPf.kerC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:38.349884+00:00
-- url     : https://prove2.me/submissions/c3a497a4-4baa-4be2-8d89-34295943d494

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_dd.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofPf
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
open LateralTheory.E.t_E6Cut
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofPf
namespace LateralTheory.E.LeafRoofPf
theorem _root_.solution : LeafKerC := by
  intro d D _ p hp
  have : p ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin d))) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro mo hmo
    by_contra hne
    push_neg at hne
    have h0 : mo = 0 := by ext i; simpa using hne i (Set.mem_univ i)
    subst h0
    exact (MvPolynomial.mem_support_iff.mp hmo) (by simpa [MvPolynomial.constantCoeff_eq] using hp)
  simpa [varIdeal, Set.image_univ] using this
end LateralTheory.E.LeafRoofPf

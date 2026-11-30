-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.LeafRepPt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:12:18.406237+00:00
-- url     : https://prove2.me/submissions/d3ff8d55-f546-4df3-beb4-d1026c436af2

import Definitions.hex_db.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRep0OfVec
import Definitions.hex_88.hex_76.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRepPtPf
import Theorems.hex_02.hex_5d.Thm_LateralTheory_CohomologicalPurity_Thom_RepPt_symm_comp
import Theorems.hex_99.hex_97.Thm_LateralTheory_CohomologicalPurity_Thom_RepPt_specEq_comp_Spec
import Theorems.hex_be.hex_ba.Thm_P2M_LateralTheory_CohomologicalPurity_Thom_RepPt_offEq_symm___91674e96ebc7
import Theorems.hex_95.hex_12.Thm_LateralTheory_CohomologicalPurity_Thom_RepPt_comp_offEq_symm
import Theorems.hex_3f.hex_0f.Thm_LateralTheory_CohomologicalPurity_Thom_RepPt_hJ
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_b4.hex_fc.Thm_LateralTheory_CohomologicalPurity_Thom_hom_ext
import Theorems.hex_89.hex_97.Thm_LateralTheory_CohomologicalPurity_Thom_off_le_C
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
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open RepPt
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution : LeafRepPt := by
  intro d R _
  refine ⟨MvPolynomial (Fin d) R, inferInstance, Ideal.span (Set.range MvPolynomial.X), MvPolynomial.C,
    Submodule.fg_span (Set.finite_range _), off_le_C _ _,
    fun U => (e₁ d R U).trans (offEq U _ _ _ (hJ d R)).symm,
    fun U => (e₂ d R U).trans (offEq U _ _ _ rfl).symm, ?_, ?_, ?_⟩
  · intro V U f v g
    refine (comp_offEq_symm f _ _ _ (hJ d R) _ _ ?_).symm
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro r; simp [e₁, symm_comp]
      · intro i; simp [e₁, Vec.map]
    · simp [e₁, Vec.map]
  · intro V U f v g
    refine (comp_offEq_symm f _ _ _ rfl _ _ ?_).symm
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r; simp [e₂, symm_comp]
    · intro i; simp [e₂, Vec.map]
  · intro U v g
    rw [← cancel_mono (off _ _).ι, Category.assoc, Scheme.Hom.resLE_comp_ι]
    simp only [Equiv.trans_apply]
    rw [offEq_symm_ι, ← Category.assoc, offEq_symm_ι, specEq_comp_Spec]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r; simp [e₁, e₂]
    · intro i; simp [e₁, e₂, Vec.tail]
end LateralTheory.CohomologicalPurity.Thom

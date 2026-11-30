-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf.presExtend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:51:11.519285+00:00
-- url     : https://prove2.me/submissions/cd69feb9-1b79-43bb-8473-adf2d4dfda1a

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b5.hex_2c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChainsSumPf
import Theorems.hex_47.hex_56.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_ChainsSumPf_presZero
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
theorem _root_.solution {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
    (J : Type*) [Category* J] [HasColimitsOfShape J C] : PreservesColimitsOfShape J (e.extendFunctor C) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro i'
  cases h : e.r i' with
  | none => exact presZero _ fun K => K.isZero_extend_X' e i' h
  | some p =>
    have hp : e.f p = i' := e.f_eq_of_r_eq_some h
    let φ : HomologicalComplex.eval C c p ≅ e.extendFunctor C ⋙ HomologicalComplex.eval C c' i' :=
      NatIso.ofComponents (fun K => (K.extendXIso e hp).symm) (fun {K L} f => by
        simp [ComplexShape.Embedding.extendFunctor, HomologicalComplex.extendMap_f _ e hp]
        exact (Iso.inv_hom_id_assoc _ _).symm)
    exact preservesColimitsOfShape_of_natIso φ
end LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf

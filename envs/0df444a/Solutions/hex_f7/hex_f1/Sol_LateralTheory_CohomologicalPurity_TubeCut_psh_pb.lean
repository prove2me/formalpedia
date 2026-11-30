-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.psh_pb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:35.236563+00:00
-- url     : https://prove2.me/submissions/e6365ae2-a0f2-434f-b7ec-e12ac466e032

import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelHocPfX
import Definitions.hex_63.hex_9e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelLevPfX
import Theorems.hex_54.hex_db.Thm_LateralTheory_CohomologicalPurity_TubeCut_types_pb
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {A : Type} {E : A → PSh} {P Y G : PSh} (ι : ∀ a, E a ⟶ P) (hP : Nonempty (IsColimit (Cofan.mk P ι)))
    (p : P ⟶ Y) (g : G ⟶ Y) (e : ∀ a, E a ⟶ Y) (he : ∀ a, ι a ≫ p = e a) :
    Nonempty (IsColimit (Cofan.mk (pullback p g) fun a =>
      pullback.map (e a) g p g (ι a) (𝟙 _) (𝟙 _) (by simp [he]) (by simp))) := by
  obtain ⟨hP⟩ := hP
  refine ⟨evaluationJointlyReflectsColimits _ fun U => (isColimitMapCoconeCofanMkEquiv _ _ _).symm ?_⟩
  have hPU := isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj U) _ _ hP
  have hQ := isLimitPullbackConeMapOfIsLimit ((evaluation _ _).obj U) pullback.condition (pullbackIsPullback p g)
  have hQ' := fun a => isLimitPullbackConeMapOfIsLimit ((evaluation _ _).obj U) pullback.condition
    (pullbackIsPullback (e a) g)
  exact (types_pb _ ⟨hPU⟩ _ _ _ (fun a => congrArg (fun t => NatTrans.app t U) (he a)) _ _ _ hQ _ _ _ hQ' _
    (fun a => by rw [← Functor.map_comp, ← Functor.map_comp, pullback.lift_fst])
    (fun a => by rw [← Functor.map_comp, pullback.lift_snd, Category.comp_id])).some
end LateralTheory.CohomologicalPurity.TubeCut

-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.etale_first_hocolim_descent_of_discrete_pullback_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:16.465877+00:00
-- url     : https://prove2.me/submissions/8acb40e9-21cb-4955-aba6-53a54013f0f0

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
import Theorems.hex_29.hex_4c.Thm_LateralTheory_CohomologicalPurity_TubeCut_eqv_sum
import Theorems.hex_0a.hex_a7.Thm_LateralTheory_CohomologicalPurity_TubeCut_inj_aug
import Theorems.hex_68.hex_55.Thm_LateralTheory_CohomologicalPurity_TubeCut_eqv_comp
import Theorems.hex_b6.hex_12.Thm_LateralTheory_CohomologicalPurity_TubeCut_eqv_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hL : LeafLevel) (hS : LeafSum) (hP : LeafDiscPb) (hD : DiscreteSimplicialPresheafPreservesCoproducts) (hU : LeafUnivSum) :
    LeafFstHoc := by
  intro hA3 R _ F J _ D Y G g c hc hj
  apply hA3
  intro n
  have e1 : disc.map ((pullback.fst (aug c hc) (disc.map g)).app n) =
      disc.map (pullbackObjIso (aug c hc) (disc.map g) n).hom ≫
        disc.map (pullback.fst ((aug c hc).app n) ((disc.map g).app n)) := by
    rw [← disc.map_comp, pullbackObjIso_hom_comp_fst]
  rw [e1]
  refine eqv_comp (eqv_iso _ _) ?_
  obtain ⟨hLc⟩ := hL J D n
  have hU' := hU _ _ _ ⟨hLc⟩ ((aug c hc).app n) ((disc.map g).app n)
  refine eqv_sum hS F _ _ (hD _ _ _ hU') (hD _ _ _ ⟨hLc⟩) _
    (fun σ => disc.map (pullback.fst (inj D n σ ≫ (aug c hc).app n) ((disc.map g).app n))) ?_ ?_
  · intro σ
    show disc.map _ ≫ disc.map _ = disc.map _ ≫ disc.map _
    refine ((disc.map_comp _ _).symm.trans (congrArg disc.map ?_)).trans (disc.map_comp _ _)
    exact pullback.lift_fst _ _ _
  · intro σ
    have h0 := hj (σ.obj 0)
    obtain ⟨e, he⟩ := hP (c (σ.obj 0)) g
    have E := inj_aug D c hc n σ
    have key : ∀ f (_ : f = c (σ.obj 0)), Eqv R (disc.map (pullback.fst f g)) F := by
      rintro f rfl
      rw [← he]
      exact eqv_comp (eqv_iso _ _) h0
    exact key _ E
end LateralTheory.CohomologicalPurity.TubeCut

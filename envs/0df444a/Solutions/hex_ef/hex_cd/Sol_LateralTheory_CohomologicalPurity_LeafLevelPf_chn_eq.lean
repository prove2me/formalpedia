-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafLevelPf.chn_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:24.48385+00:00
-- url     : https://prove2.me/submissions/6071942d-fb81-4630-a8b9-23388e762149

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_21.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLevelPf
import Theorems.hex_bd.hex_89.Thm_LateralTheory_CohomologicalPurity_LeafLevelPf_elt_eqToHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafLevelPf
open LateralTheory.CohomologicalPurity.TubeCut
variable {J : Type} [SmallCategory J]
namespace LateralTheory.CohomologicalPurity.LeafLevelPf
theorem _root_.solution (D : J ⥤ PSh) (n : SimplexCategoryᵒᵖ) (U : Scheme.{0}ᵒᵖ) (x : ((hoc D).obj n).obj U) :
    (inj D n (chn x ⋙ CategoryOfElements.π _)).app U (chn x |>.obj 0).2 = x := by
  change mkChn (F := D.flip.obj U) _ _ _ = chn x
  fapply CategoryTheory.Functor.ext
  · intro i
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ((chn x).map (homOfLE (Fin.zero_le i))).2
  · intro i k g
    apply CategoryOfElements.ext
    rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val]
    erw [elt_eqToHom, elt_eqToHom]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
end LateralTheory.CohomologicalPurity.LeafLevelPf

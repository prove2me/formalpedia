-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.basis_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:36:20.771153+00:00
-- url     : https://prove2.me/submissions/8745a6ed-83de-4dd0-a43a-4f51719fd691

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {O M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M] (Sg : Submodule O M)
    {ιb : Type} (b : Module.Basis ιb O Sg) (hc : ∃ T : Submodule O M, IsCompl Sg T) (Pr : M → Prop)
    (hb : ∀ i, Pr (b i : M)) :
    ∃ B : Fin (Module.finrank O Sg) → M, (∀ i, Pr (B i)) ∧ LinearIndependent O B ∧
      ∃ T : Submodule O M, IsCompl (Submodule.span O (Set.range B)) T := by
  classical
  by_cases hfin : Finite ιb
  · have := Fintype.ofFinite ιb
    let e : ιb ≃ Fin (Module.finrank O Sg) :=
      Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
    refine ⟨fun i => (b (e.symm i) : M), fun i => hb _, ?_, ?_⟩
    · exact (b.linearIndependent.map' Sg.subtype (Submodule.ker_subtype Sg)).comp e.symm e.symm.injective
    · have hr : Set.range (fun i => (b (e.symm i) : M)) = Sg.subtype '' Set.range b := by
        rw [← Set.range_comp]
        exact e.symm.surjective.range_comp (fun j => (b j : M))
      obtain ⟨T, hT⟩ := hc
      refine ⟨T, ?_⟩
      rw [hr, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
      exact hT
  · have := Module.Free.of_basis b
    have hnf : ¬ Module.Finite O Sg := fun h => hfin (Module.Finite.finite_basis b)
    rw [Module.finrank_of_not_finite hnf]
    refine ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, ⊤, ?_⟩
    rw [Set.range_eq_empty, Submodule.span_empty]
    exact isCompl_bot_top
end Formalism.MainNotions.Pf14

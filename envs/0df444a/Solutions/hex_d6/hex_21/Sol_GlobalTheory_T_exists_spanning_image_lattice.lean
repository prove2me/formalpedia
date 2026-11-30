-- Prove2me | solution 1 for GlobalTheory.T.exists_spanning_image_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:23:53.090269+00:00
-- url     : https://prove2.me/submissions/89cb6760-f765-402b-bb29-f7d2720f9501

import Mathlib
import Definitions.hex_a2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanningImageLattice
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_99.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanningImageLatticeStatement
import Theorems.hex_a9.hex_18.Thm_GlobalTheory_image_integral_points_eq_span_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (h : ℕ) (π : (Fin h → C) →ₗ[C] V), Function.Surjective π → ∃ g : Fin h → V, Submodule.span C (Set.range g) = ⊤ ∧ Set.range (fun t : Fin h → O => π (fun i => algebraMap O C (t i))) = (Submodule.span O (Set.range g) : Set V) := by
  first | exact @GlobalTheory.image_integral_points_eq_span_of_surjective | exact GlobalTheory.image_integral_points_eq_span_of_surjective | (intros; apply GlobalTheory.image_integral_points_eq_span_of_surjective <;> assumption)
end _root_.GlobalTheory.T

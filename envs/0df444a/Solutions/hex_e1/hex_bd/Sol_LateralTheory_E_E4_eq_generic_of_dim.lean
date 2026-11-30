-- Prove2me | solution 1 for LateralTheory.E.E4.eq_generic_of_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:28.850589+00:00
-- url     : https://prove2.me/submissions/68753446-0ce7-4ee8-8149-d6e8f9ce9fd0

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_f1.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafPtPf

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
open LateralTheory LateralTheory.E LateralTheory.E.E4
namespace LateralTheory.E.E4
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (hd : topologicalKrullDim X ≤ 0) (x : X) :
    x = genericPoint X := by
  have hmax := (Order.krullDim_nonpos_iff_forall_isMax).1 hd
  let S : TopologicalSpace.IrreducibleCloseds X :=
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  let T : TopologicalSpace.IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hST : S ≤ T := fun _ _ => Set.mem_univ _
  have hTS : T ≤ S := hmax S hST
  have h1 : genericPoint X ⤳ x := genericPoint_specializes x
  have h2 : x ⤳ genericPoint X := by
    rw [specializes_iff_mem_closure]
    exact hTS (Set.mem_univ (genericPoint X))
  exact (h2.antisymm h1).eq
end LateralTheory.E.E4

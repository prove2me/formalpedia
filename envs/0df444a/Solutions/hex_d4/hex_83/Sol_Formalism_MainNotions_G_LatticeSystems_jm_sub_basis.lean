-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jm_sub_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:34:17.375905+00:00
-- url     : https://prove2.me/submissions/0d200d93-965e-4b77-9d5b-397ef007066b

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {O Kf X : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X]
    [Module O X] [IsScalarTower O Kf X] {I : Type} (Pf : I → X) (hli : LinearIndependent Kf Pf)
    (Vs : Submodule Kf X) (hsp : Submodule.span Kf (Set.range Pf) = Vs)
    (A : Submodule O X) (hA : Submodule.span O (Set.range Pf) = A) :
    ∃ b0 : Module.Basis I Kf Vs,
      A.comap (Vs.subtype.restrictScalars O) = Submodule.span O (Set.range b0) := by
  subst hsp
  subst hA
  refine ⟨Module.Basis.span hli, ?_⟩
  have h1 : (Submodule.span O (Set.range (Module.Basis.span hli))).map
      ((Submodule.span Kf (Set.range Pf)).subtype.restrictScalars O) = Submodule.span O (Set.range Pf) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext i
    exact congrArg Subtype.val (Module.Basis.span_apply hli i)
  rw [← h1, Submodule.comap_map_eq_of_injective]
  exact Subtype.val_injective
end Formalism.MainNotions.G.LatticeSystems

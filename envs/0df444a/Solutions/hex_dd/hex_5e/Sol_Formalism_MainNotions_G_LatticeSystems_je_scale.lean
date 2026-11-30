-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.je_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:36:50.197382+00:00
-- url     : https://prove2.me/submissions/0efb8f4c-61a1-4c4c-89f0-f022625e828b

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {O Kf X Y : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X]
    [Module O X] [IsScalarTower O Kf X] [AddCommGroup Y] [Module Kf Y] [Module O Y] [IsScalarTower O Kf Y]
    (c : Kf) (M : Submodule O X) (M' : Submodule O Y) (f : X →ₗ[Kf] Y) (h : ∀ y ∈ M, f y ∈ M') (x : X)
    (hx : x ∈ scale c M) : f x ∈ scale c M' := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨f y, h y hy, (map_smul f c y).symm⟩
end Formalism.MainNotions.G.LatticeSystems

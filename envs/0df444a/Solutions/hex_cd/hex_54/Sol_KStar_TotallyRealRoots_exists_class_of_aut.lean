-- Prove2me | solution 1 for KStar.TotallyRealRoots.exists_class_of_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:51.531798+00:00
-- url     : https://prove2.me/submissions/b018afb9-d690-4069-bf52-c38b3ed6b8cd

import Definitions.hex_c5.hex_e4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDefs
import Definitions.hex_6e.hex_8d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
namespace KStar.TotallyRealRoots
theorem _root_.solution {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {N : ℕ} [NeZero N]
    (g : Ω ≃+* Ω) : ∃ a : (ZMod N)ˣ, ∀ ζ : Ω, ζ ^ N = 1 → g ζ = ζ ^ (a : ZMod N).val := by
  have hn : Nat.card (rootsOfUnity N Ω) = N := HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N
  refine ⟨modularCyclotomicCharacter Ω hn g, fun ζ hζ => ?_⟩
  have := modularCyclotomicCharacter.spec Ω hn g (t := (rootsOfUnity.mkOfPowEq ζ hζ : Ωˣ)) (rootsOfUnity.mkOfPowEq ζ hζ).2
  simpa using this
end KStar.TotallyRealRoots

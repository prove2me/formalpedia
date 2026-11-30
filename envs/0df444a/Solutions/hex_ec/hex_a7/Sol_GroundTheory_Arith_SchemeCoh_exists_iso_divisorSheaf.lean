-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_iso_divisorSheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:34:42.832738+00:00
-- url     : https://prove2.me/submissions/defead77-f0e7-4c08-b4cc-aca507277415

import Mathlib
import Definitions.hex_57.hex_97.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorTensor
import Definitions.hex_05.hex_82.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorInvertible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MonoidalCategory
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X]
  {P : PMod X} {U₀ : X.Opens} {s₀ : P.obj (op U₀)} (hs₀ : IsBasisOn P U₀ s₀) [Nonempty U₀]
variable {L : X.Modules} (hL : IsInvertibleSheaf L)
variable [IsNoetherian X] [IsLocallyFactorial X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hL : IsInvertibleSheaf L) :
    ∃ D : WeilDivisor X, Nonempty (L ≅ divisorSheaf D) :=
  ⟨divisorOfInvertible hL, ⟨asIso (toDivisorSheaf hL)⟩⟩
end GroundTheory.Arith.SchemeCoh

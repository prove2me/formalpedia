-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB.smallGenericPerturbation_fixesHorizontal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:14:09.492576+00:00
-- url     : https://prove2.me/submissions/03ce7995-5dc3-4dcd-b8eb-25122ead86ba

import Definitions.hex_94.hex_6b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMarginAffinePullback
import Definitions.hex_e1.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBStepsOneToSix
import Definitions.hex_39.hex_94.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteB
import Theorems.hex_b7.hex_11.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteB_exists_smallGenericPerturbation_affinePullback

set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open StableFullCollarOriginMargin
open StableFullCollarOriginMarginAffinePullback
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB
theorem _root_.solution
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    (G : GeometricInput hp F₀ F₁ H A₀ A₁)
    {eps : Real} (heps : 0 < eps) :
    ∃ R : SmallGenericPerturbationResult hp
        (baseData hp F₀ F₁ H A₀ A₁).collar.cells
        (baseData hp F₀ F₁ H A₀ A₁).assignment eps
        (baseData hp F₀ F₁ H A₀ A₁).margin,
      ∀ {s : Parameter hp (baseData hp F₀ F₁ H A₀ A₁).collar.cells},
        IsFrozenParameter hp (baseData hp F₀ F₁ H A₀ A₁).collar.cells s →
        assignmentOfMovableParameters hp
            (baseData hp F₀ F₁ H A₀ A₁).collar.cells
            (baseData hp F₀ F₁ H A₀ A₁).assignment R.move s =
          (baseData hp F₀ F₁ H A₀ A₁).assignment s := by
  obtain ⟨R⟩ := exists_smallGenericPerturbation_affinePullback
    hp F₀ F₁ H A₀ A₁ G heps
  exact ⟨R, fun hs => R.fixesFrozen hs⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB

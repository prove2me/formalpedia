-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.fullCollarOriginMargin_of_fineFullCollarConstruction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:40.87537+00:00
-- url     : https://prove2.me/submissions/f84b48e7-2ccd-4076-bfe0-e8dd3c3e2212

import Definitions.hex_9c.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyFineMargin
import Definitions.hex_2a.hex_7a.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMargin

set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open StablePatchedHomotopyFineMargin
open EquivariantPrismGenericPerturbation
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin
theorem _root_.solution
    (HC : FineFullCollarConstructionTheorem) :
    ∀ {p : Nat} (hp : Nat.Prime p)
      (F₀ F₁ : ZeroFreeMap hp)
      (H : ZeroFreeHomotopy hp F₀ F₁)
      (A₀ : StableRegularApproximation hp F₀.map)
      (A₁ : StableRegularApproximation hp F₁.map),
        Nonempty (FullCollarOriginMarginData hp H A₀ A₁) := by
  intro p hp F₀ F₁ H A₀ A₁
  exact ⟨FullCollarOriginMarginData.ofFineFullCollarData
    (Classical.choice (HC hp F₀ F₁ H A₀ A₁))⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin

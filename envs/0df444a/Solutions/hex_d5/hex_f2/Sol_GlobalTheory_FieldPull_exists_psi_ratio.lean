-- Prove2me | solution 1 for GlobalTheory.FieldPull.exists_psi_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:42.59999+00:00
-- url     : https://prove2.me/submissions/08167dc1-fdf0-4f21-b7c9-579d01ca7d01

import Mathlib
import Definitions.hex_46.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsPullDegOfVal
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
noncomputable section
open GlobalTheory GlobalTheory.FieldPull
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull
namespace GlobalTheory.FieldPull
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (ψ : TauTwist.PsiFam D)
    (hψ : ∀ χ, (ψ χ).IsGen) (χ : D.X) : ∃ u : (FractionRing R)ˣ, ∀ (z : (TK R).left) J, Good D.P.L z J →
      val (D.psi χ) (𝟙 _) z J = TauTwist.unitAt (A := FractionRing R) (Z := (TK R).left) (𝟙 _) z u * val (ψ χ) (𝟙 _) z J :=
  TauTwist.exists_ratio (F := FractionRing R) D.P.isLB (fun _ _ _ => rfl) (D.psi_gen χ) (hψ χ)
end GlobalTheory.FieldPull

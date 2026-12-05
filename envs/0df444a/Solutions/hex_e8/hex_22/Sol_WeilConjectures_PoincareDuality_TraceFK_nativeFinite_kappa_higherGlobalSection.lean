-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.nativeFinite_kappa_higherGlobalSection
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:35:01.425637+00:00
-- url     : https://prove2.me/submissions/da9a1567-a2a1-4e57-b55e-b8aa20de0f72

import Mathlib
import Theorems.hex_df.hex_46.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_Gamma_higherGlobalSection
import Theorems.hex_70.hex_31.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_kappa_homology_action
import Theorems.hex_84.hex_12.Thm_WeilConjectures_PoincareDuality_TraceFK_sheafIso_section_square_cancel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.nativeFinite_kappa_higherGlobalSection`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)


namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The derived comparison with a finite pushforward on global classes -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (z : F.H 2) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) 2
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let a := rightDerivedPlusReadNatIso H 2 ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) 2).symm
    let b := rightDerivedPlusReadNatIso G 2 ≪≫
      (higherDirectImageRightDerivedNatIso q 2).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    κ.hom.app (op (topEtale S))
      (higherGlobalSection (p ≫ q) 2 (extPrecompIso eP F 2 z)) =
    higherGlobalSection q 2
      (extPrecompIso eQ (Pp.obj F) 2 ((HFiniteEquiv p F 2).symm z)) := by
  intro SP H₂ Pp G H a b u α κ eP eQ
  exact sheafIso_section_square_cancel κ _ _ _
    (nativeFinite_kappa_homology_action p q R) (topEtale S) _ _
    (nativeFinite_Gamma_higherGlobalSection p q R z)

end WeilConjectures.PoincareDuality.TraceFK
end

end

-- Prove2me | solution 1 for WeilConjectures.Etale.pullPlusShriekComp_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:59.601023+00:00
-- url     : https://prove2.me/submissions/640380ef-33b7-4a4b-ad60-42e4299c2831

import Mathlib
import Definitions.hex_21.hex_89.Def_WeilConjectures_Etale_PullPlusShriekCompSingleDefs
import Theorems.hex_38.hex_9e.Thm_WeilConjectures_Homological_derivedSingle_compIso
import Theorems.hex_ea.hex_5e.Thm_WeilConjectures_Homological_derivedSingle_natIso
import Theorems.hex_bc.hex_7d.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_iota

attribute [local instance] WeilConjectures.Etale.r2csShriekLimits WeilConjectures.Etale.r2csShriekColimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pullPlusShriekComp_single`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)
open WeilConjectures.Homological
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- The derived composition isomorphism of extensions by zero on a complex concentrated in one degree -/
theorem _root_.solution {X Y Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι]
    (k : Y ⟶ Q) [IsOpenImmersion k] (F : SmallEtaleAbelianSheaf X) (n : ℤ) :
    (pPSC ι k).hom.app ((DerivedCategory.Plus.singleFunctor _ n).obj F) ≫
        (pullPlus (shriek k)).map ((exactPlusSingleNatIso (shriek ι) n).hom.app F) ≫
        (exactPlusSingleNatIso (shriek k) n).hom.app ((shriek ι).obj F) =
      (exactPlusSingleNatIso (shriek (ι ≫ k)) n).hom.app F ≫
        (DerivedCategory.Plus.singleFunctor _ n).map ((shriekCompIso ι k).hom.app F) := by
  have hp : DerivedCategory.Plus.ι.map ((pPSC ι k).hom.app ((DerivedCategory.Plus.singleFunctor _ n).obj F)) =
      (derivedNatIso (shriekCompIso ι k)).hom.app
          (DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ n).obj F)) ≫
        (derivedCompIso (shriek ι) (shriek k)).inv.app
          (DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ n).obj F)) :=
    congr_app (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
      (X := pullPlus (shriek (ι ≫ k))) (Y := pullPlus (shriek ι) ⋙ pullPlus (shriek k))
      (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
        (derivedNatIso (shriekCompIso ι k) ≪≫ (derivedCompIso (shriek ι) (shriek k)).symm)).hom) _
  have h2 : DerivedCategory.Plus.ι.map ((pullPlus (shriek k)).map ((exactPlusSingleNatIso (shriek ι) n).hom.app F)) =
      (shriek k).mapDerivedCategory.map (((shriek ι).mapDerivedCategorySingleFunctor n).hom.app F) := by
    rw [← WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota]; rfl
  refine (ObjectProperty.fullyFaithfulι _).map_injective ?_
  simp only [Functor.map_comp]
  rw [hp, h2, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota, ← derivedSingle_compIso]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app_assoc]
  exact derivedSingle_natIso (shriekCompIso ι k) n F

end WeilConjectures.Etale
end

end

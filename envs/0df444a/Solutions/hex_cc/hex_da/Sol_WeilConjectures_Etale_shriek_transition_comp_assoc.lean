-- Prove2me | solution 1 for WeilConjectures.Etale.shriek_transition_comp_assoc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:08.300914+00:00
-- url     : https://prove2.me/submissions/177564cf-cd1c-422f-a216-8c9e92ebffbf

import Mathlib
import Theorems.hex_49.hex_3e.Thm_WeilConjectures_Etale_shriekCompIso_assoc_openImmersion
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriek_transition_comp_assoc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

set_option Elab.async false

set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Extension by zero of a transition, against the associativity isomorphisms -/
theorem _root_.solution {W' W U P : Scheme.{0}} (b : W' ⟶ W) [IsOpenImmersion b] (ι : W ⟶ U)
    [IsOpenImmersion ι] (j : U ⟶ P) [IsOpenImmersion j] (F : SmallEtaleAbelianSheaf W')
    (G : SmallEtaleAbelianSheaf W) (μ : (shriek b).obj F ⟶ G) :
    (shriek j).map ((shriekCompIso b ι).hom.app F ≫ (shriek ι).map μ) ≫ (shriekCompIso ι j).inv.app G =
      (shriekCompIso (b ≫ ι) j).inv.app F ≫
        (eqToHom (by simp only [Category.assoc]) : shriek ((b ≫ ι) ≫ j) ⟶ shriek (b ≫ ι ≫ j)).app F ≫
        (shriekCompIso b (ι ≫ j)).hom.app F ≫ (shriek (ι ≫ j)).map μ := by
  have hA := congrArg (fun t => NatTrans.app t F) (shriekCompIso_assoc_openImmersion b ι j)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp] at hA
  have hN := (shriekCompIso ι j).inv.naturality μ
  simp only [Functor.comp_map] at hN
  have k1 : (shriek j).map ((shriekCompIso b ι).hom.app F) ≫ (shriekCompIso ι j).inv.app ((shriek b).obj F) =
      (shriekCompIso (b ≫ ι) j).inv.app F ≫
        (eqToHom (by simp only [Category.assoc]) : shriek ((b ≫ ι) ≫ j) ⟶ shriek (b ≫ ι ≫ j)).app F ≫
        (shriekCompIso b (ι ≫ j)).hom.app F := by
    rw [← cancel_epi ((shriek j).map ((shriekCompIso b ι).inv.app F)), ← Functor.map_comp_assoc,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hA, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  rw [Functor.map_comp, Category.assoc, hN, reassoc_of% k1]

end WeilConjectures.Etale
end

end

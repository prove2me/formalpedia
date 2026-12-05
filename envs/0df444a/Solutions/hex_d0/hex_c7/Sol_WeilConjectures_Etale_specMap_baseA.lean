-- Prove2me | solution 1 for WeilConjectures.Etale.specMap_baseA
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:08.119865+00:00
-- url     : https://prove2.me/submissions/24527054-ede2-4311-a6a0-bd2a0621640b

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.specMap_baseA`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

variable {A : Type}
  [CommRing A]
  {K : Type}
  [Field K]
  {X : Scheme.{0}}
  (f : X ⟶ Spec (.of A))
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X)

private def toNbhdId (V : Nbhd a) : V ⟶ nbhdId a :=
  ⟨MorphismProperty.Over.homMk V.1.hom (Category.comp_id _) trivial, by
    apply Over.OverMorphism.ext
    exact Over.w V.2⟩

/-- $\operatorname{Spec}$ of the map $A\to\mathcal O^{sh}_{X,a}$ -/
theorem _root_.solution : Spec.map (baseA f a) = ShStalk.tc a ≫ f := by
  let i := ShStalk.i₀ a
  let V := (ShStalk.J₀ a).obj i
  haveI hV : IsAffine V.1.left := ((ShStalk.incl a).obj i).2
  have h1 : ShStalk.tc a = ShStalk.sig a V ≫ V.1.hom := by
    rw [ShStalk.tc, ShStalk.cD_π_app]
    rfl
  have h2 : colimit.ι (shDiagram a) (op (nbhdId a)) =
      V.1.hom.appTop ≫ colimit.ι (shDiagram a) (op V) :=
    (colimit.w (shDiagram a) (toNbhdId a V).op).symm
  rw [h1, Category.assoc]
  refine Eq.trans ?_ (ShStalk.spec_isoSpec_comp (colimit.ι (shDiagram a) (op V)) (V.1.hom ≫ f)).symm
  rw [Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  congr 1
  rw [baseA, h2]
  simp only [Scheme.Hom.comp_appTop, Category.assoc]
  rfl

end WeilConjectures.Etale
end

end

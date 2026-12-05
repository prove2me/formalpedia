-- Prove2me | solution 1 for WeilConjectures.Etale.exists_lift_image_of_isClosedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:17.241258+00:00
-- url     : https://prove2.me/submissions/044d45a0-82f7-4141-bb29-8919458f1c09

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_lift_image_of_isClosedImmersion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

/-- A morphism factoring through a closed immersion factors through its scheme-theoretic image -/
theorem _root_.solution {W Y Z : Scheme.{0}} (f : W ⟶ Y) (c : Z ⟶ Y)
    [IsClosedImmersion c] (g : W ⟶ Z) (h : g ≫ c = f) :
    ∃ l : f.image ⟶ Z, l ≫ c = f.imageι := by
  have hle : c.ker ≤ f.ker := by
    rw [← h]
    exact Scheme.Hom.le_ker_comp g c
  refine ⟨Scheme.IdealSheafData.inclusion hle ≫ inv c.toImage, ?_⟩
  have e : inv c.toImage ≫ c = c.imageι := by
    rw [IsIso.inv_comp_eq, Scheme.Hom.toImage_imageι]
  rw [Category.assoc, e]
  exact Scheme.IdealSheafData.inclusion_subschemeι hle

variable {K : Type}
  [Field K]
  {X Y P Q S X' Y' P' Q' S' : Scheme.{0}}
  (w : S ⟶ Spec (.of K))
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (p : P ⟶ S)
  [IsProper p]
  (k : Y ⟶ Q)
  (q : Q ⟶ S)
  [IsProper q]
  [LocallyOfFiniteType (p ≫ w)]
  [LocallyOfFiniteType (q ≫ w)]
  [TopologicalSpace.NoetherianSpace X]
  (f : X ⟶ Y)
  (h : j ≫ p = (f ≫ k) ≫ q)
  (w' : S' ⟶ Spec (.of K))
  (j' : X' ⟶ P')
  [IsOpenImmersion j']
  (p' : P' ⟶ S')
  [IsProper p']
  (q' : Q' ⟶ S')
  [IsProper q']
  [LocallyOfFiniteType (p' ≫ w')]
  [LocallyOfFiniteType (q' ≫ w')]
  [TopologicalSpace.NoetherianSpace X']

end WeilConjectures.Etale
end

end

-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isIntegral_U_primeB
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:43:07.619529+00:00
-- url     : https://prove2.me/submissions/1af61bb8-d0cb-47f6-aa53-b54e973e0be7

import Mathlib
import Definitions.hex_eb.hex_43.Def_WeilConjectures_TraceFormula_FinitenessSteinGenIntegral

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isIntegral_U_primeB`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] [IsDomain A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A)
  [IsClosedImmersion i0] {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]
  [Etale p] [IsIntegral U']

variable {K : Type} [Field K] [Algebra K A]

/-- The base-changed cover over a radicial extension is integral -/
theorem _root_.solution {a : A} (ha : a ≠ 0) (R : RadicialData K A a) :
    AlgebraicGeometry.IsIntegral (U'B i0 p R.A') := by
  have := isIntegral_U'B_away i0 p ha
  have : IsReduced (U'B i0 p R.A') := isReduced_U'B i0 p R.A'
  let g := Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) R.A'))
  have : Module.Finite (Localization.Away a) R.A' := R.finite
  have hI : IsIntegralHom g := IsIntegralHom.SpecMap_iff.2 fun x ↦ Algebra.IsIntegral.isIntegral x
  have hS : Surjective g := R.surjective
  have hU : UniversallyInjective g := R.universallyInjective
  have hP := (isPullback_u'Map_comp i0 p (Localization.Away a) R.A').paste_vert
    (P1.isPullback_bcMap (Localization.Away a) R.A')
  let f := u'Map i0 p (Localization.Away a) R.A'
  have : IsIntegralHom f := MorphismProperty.of_isPullback (P := @IsIntegralHom) hP.flip hI
  have : Surjective f := MorphismProperty.of_isPullback (P := @Surjective) hP.flip hS
  have : UniversallyInjective f :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) hP.flip hU
  let e := (Equiv.ofBijective f ⟨f.injective, f.surjective⟩).toHomeomorphOfContinuousClosed
    f.continuous f.isClosedMap
  have : IrreducibleSpace (U'B i0 p R.A') := (Homeomorph.irreducibleSpace_iff e).mpr inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end WeilConjectures.TraceFormula.Finiteness
end

end

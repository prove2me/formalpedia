-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.bijective_res_bcMap_kmap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:59:47.205149+00:00
-- url     : https://prove2.me/submissions/b8c1f96b-4716-4942-b21d-fa571d416497

import Mathlib
import Definitions.hex_cb.hex_77.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedResHeavy
import Theorems.hex_01.hex_04.Thm_WeilConjectures_HigherDirectImage_Res_bijective_res_of_universalHomeo

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.bijective_res_bcMap_kmap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Local

variable {X X' : Scheme.{0}}
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

end Local

section Ring

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

end Ring

section Res

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

/-- Restriction along an algebraic extension of separably closed fields -/
theorem _root_.solution (hA : Function.Surjective (algebraMap A A'))
    (F : SmallEtaleAbelianSheaf (P1 (HigherDirectImage.Curve.kap (s' ≫ gA A A')))) (q : ℕ) :
    letI := (kmap A s').toAlgebra
    Function.Bijective (GabberAffine.res
      (P1.bcMap (HigherDirectImage.Curve.kap (s' ≫ gA A A')) (HigherDirectImage.Curve.kap s')) F q) := by
  letI := (kmap A s').toAlgebra
  have := kap_isAlgebraic s' hA
  let κ := HigherDirectImage.Curve.kap (s' ≫ gA A A')
  let κ' := HigherDirectImage.Curve.kap s'
  have hI : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))) :=
    IsIntegralHom.SpecMap_iff.2 fun x ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := κ) (x : κ')).isIntegral
  have hU : UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))) := by
    refine ((tfae_universallyInjective _).out 0 1).2 ?_
    intro K _ a b h
    dsimp only at h
    rw [← Spec.map_preimage a, ← Spec.map_preimage b, ← Spec.map_comp, ← Spec.map_comp] at h
    rw [← Spec.map_preimage a, ← Spec.map_preimage b]
    congr 1
    have hf : (Spec.preimage a).hom.comp (algebraMap κ κ') =
        (Spec.preimage b).hom.comp (algebraMap κ κ') :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    exact CommRingCat.hom_ext (IsPurelyInseparable.injective_comp_algebraMap κ κ' K hf)
  have hS : Surjective (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))) :=
    ⟨fun _ ↦ ⟨⟨⊥, Ideal.isPrime_bot⟩, Subsingleton.elim _ _⟩⟩
  have hP := P1.isPullback_bcMap κ κ'
  have : IsIntegralHom (P1.bcMap κ κ') :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) hP.flip hI
  have : UniversallyInjective (P1.bcMap κ κ') :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) hP.flip hU
  have : Surjective (P1.bcMap κ κ') := MorphismProperty.of_isPullback (P := @Surjective) hP.flip hS
  exact HigherDirectImage.Res.bijective_res_of_universalHomeo _ F q

end Res

end WeilConjectures.TraceFormula.Finiteness
end

end

-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNormOver_components
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:58:03.380648+00:00
-- url     : https://prove2.me/submissions/6f7d01e2-08ba-4e2f-a089-24e549929655

import Mathlib
import Definitions.hex_0e.hex_00.Def_WeilConjectures_PoincareDuality_TraceFKChartGammaComponents
import Definitions.hex_16.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGmAffine
import Theorems.hex_c6.hex_1f.Thm_WeilConjectures_PoincareDuality_TraceFK_chartAffineNorm_splitField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNormOver_components`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped BigOperators

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The norm splits over components -/
theorem _root_.solution {S T : Scheme.{0}} (f : S ⟶ T)
    [IsFinite f] [Flat f] [IsLocallyNoetherian T] (V : T.Etale) [IsAffine V.left]
    {K I : Type} [Field K] [Fintype I] {C : I → Scheme.{0}} {L : I → Type}
    [∀ i, CommRing (L i)]
    (j : ∀ i, C i ⟶ ((smallEtaleBaseChange f).obj V).left)
    (h : IsColimit (Cofan.mk _ j))
    (e : Γ(V.left, ⊤) ≃+* K) (E : ∀ i, Γ(C i, ⊤) ≃+* L i)
    (z : Γ(((smallEtaleBaseChange f).obj V).left, ⊤)) :
    let p : ((smallEtaleBaseChange f).obj V).left ⟶ V.left := pullback.fst V.hom f
    e (chartNormOver f V z) =
      ∏ i, (let φ := (E i).toRingHom.comp ((j i ≫ p).appTop.hom.comp e.symm.toRingHom)
            let : Algebra K (L i) := φ.toAlgebra
            Algebra.norm K (E i ((j i).appTop z))) := by
  intro p
  let Q := (chartGammaComponents C j h).trans (RingEquiv.piCongrRight E)
  have hQ (x : Γ(((smallEtaleBaseChange f).obj V).left, ⊤)) (i : I) :
      Q x i = E i ((j i).appTop x) :=
    congrArg (E i) (chartGammaComponents_apply C j h x i)
  let φ := fun i : I ↦ (Pi.evalRingHom L i).comp
    (Q.toRingHom.comp (p.appTop.hom.comp e.symm.toRingHom))
  have hφ (i : I) : φ i = (E i).toRingHom.comp ((j i ≫ p).appTop.hom.comp e.symm.toRingHom) := by
    apply RingHom.ext
    intro x
    exact (hQ (p.appTop (e.symm x)) i).trans (congrArg (E i)
      ((ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop (j i) p) (e.symm x)).symm))
  let a := (smallEtaleBaseChange f).obj V
  have hFin : IsFinite p := MorphismProperty.pullback_fst (P := @IsFinite) V.hom f ‹IsFinite f›
  have hFlat : Flat p := MorphismProperty.pullback_fst (P := @Flat) V.hom f ‹Flat f›
  have hAff : IsAffine a.left :=
    @isAffine_of_isAffineHom _ _ p (by letI := hFin; infer_instance) ‹IsAffine V.left›
  have hEtale : Etale V.hom := V.prop
  have hNoeth : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (Y := T) V.hom
  have hn := @chartAffineNorm_splitField a.left V.left p hAff ‹IsAffine V.left› hNoeth
    hFin hFlat K I _ _ L _ e Q z
  refine hn.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg₂ (fun (m : K →+* L i) (x : L i) ↦
    let : Algebra K (L i) := m.toAlgebra
    Algebra.norm K x) (hφ i) (hQ z i)

end WeilConjectures.PoincareDuality.TraceFK
end

end

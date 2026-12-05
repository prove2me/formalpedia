-- Prove2me | solution 1 for WeilConjectures.Etale.finiteChart_modelTrace_corner_literal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T10:24:35.818669+00:00
-- url     : https://prove2.me/submissions/6ac5f518-f4d7-458b-9723-8c77781fc5eb

import Mathlib
import Definitions.hex_20.hex_a7.Def_WeilConjectures_Etale_KcNatHyp
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Theorems.hex_96.hex_84.Thm_WeilConjectures_Etale_finiteChart_modelTrace_corner

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteChart_modelTrace_corner_literal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

private theorem kcNatHyp_of_assoc {V C' C P' P S : Type*} [Category V] [Category C'] [Category C] [Category P']
    [Category P] [Category S]
    (L : ℕ ⥤ V) (cs' : V ⥤ C') (cs : V ⥤ C) (j'! : C' ⥤ P') (j! : C ⥤ P) (Fm : C' ⥤ C)
    (R' : P' ⥤ S) (R : P ⥤ S) (E : S ⥤ V) (H' : P' ⥤ V) (H : P ⥤ V)
    (coh' : H' ≅ R' ⋙ E) (coh : H ≅ R ⋙ E)
    (cor : (L ⋙ cs') ⋙ j'! ⋙ R' ≅ (L ⋙ cs') ⋙ Fm ⋙ j! ⋙ R) (q : cs' ⋙ Fm ⟶ cs)
    (T : (L ⋙ cs) ⋙ j! ⋙ H ⟶ L) (T' : (L ⋙ cs') ⋙ j'! ⋙ H' ⟶ L)
    (h : T' = Functor.whiskerLeft ((L ⋙ cs') ⋙ j'!) coh'.hom ≫
      (Functor.associator ((L ⋙ cs') ⋙ j'!) R' E).inv ≫
      Functor.whiskerRight (Functor.associator (L ⋙ cs') j'! R').hom E ≫
      Functor.whiskerRight cor.hom E ≫
      Functor.whiskerRight (Functor.whiskerLeft (L ⋙ cs') (Functor.associator Fm j! R).inv) E ≫
      Functor.whiskerRight (Functor.associator (L ⋙ cs') (Fm ⋙ j!) R).inv E ≫
      (Functor.associator ((L ⋙ cs') ⋙ (Fm ⋙ j!)) R E).hom ≫
      Functor.whiskerLeft ((L ⋙ cs') ⋙ Fm ⋙ j!) coh.inv ≫
      (Functor.associator (L ⋙ cs') (Fm ⋙ j!) H).hom ≫
      Functor.whiskerLeft (L ⋙ cs') (Functor.associator Fm j! H).hom ≫
      (Functor.associator (L ⋙ cs') Fm (j! ⋙ H)).inv ≫
      Functor.whiskerRight (Functor.associator L cs' Fm).hom (j! ⋙ H) ≫
      Functor.whiskerRight (Functor.whiskerLeft L q) (j! ⋙ H) ≫ T) :
    KcNatHyp L cs' cs j'! j! Fm R' R E H' H coh' coh cor q T T' := by
  unfold KcNatHyp
  rw [h]
  ext ν
  simp

set_option backward.isDefEq.respectTransparency.types false in

/-- Model traces through the finite chart corner at the literal models -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X W W' : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    [TopologicalSpace.NoetherianSpace W] [TopologicalSpace.NoetherianSpace W'] (hbproj : LocallyProjective K b)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ g)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (a' : Model (b ≫ u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    (hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥((ι ≫ g).base ⁻¹' {s}) ≤ d)
    (fac'' : (𝟙 W' ≫ ι') ≫ g = (𝟙 W' ≫ b) ≫ ι ≫ g)
    (afac : a'.j ≫ a'.p = (𝟙 W' ≫ b) ≫ u) :
    haveI : IsFinite (openFiniteModel (𝟙 W') b).p := (inferInstance : IsFinite b)
    haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
    KcNatHyp (CurveTr.Lseq ℓ) (constantSheaf (smallEtaleSiteTopology W') Ab.{1})
      (constantSheaf (smallEtaleSiteTopology W) Ab.{1}) (shriek (𝟙 W' ≫ ι')) (shriek ι) (RfShriek.higher (𝟙 W') b 0)
      (higherDirectImage g (2 * d)) (higherDirectImage g (2 * d)) (terminalEvaluation (Spec (.of K)))
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)) (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d))
      (cohomologyAsHigherSectionsNatIso g (2 * d)) (cohomologyAsHigherSectionsNatIso g (2 * d))
      (finiteChartCorner ℓ hℓ K d (𝟙 W' ≫ b) (openFiniteModel (𝟙 W') b) hbproj ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj hdf rfl
        ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj)
      (qfTraceConst (openFiniteModel (𝟙 W') b))
      (modelTraceLevels ℓ hℓ d ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj u hu a ha)
      (modelTraceLevels ℓ hℓ d ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj ((𝟙 W' ≫ b) ≫ u)
        (by rw [Category.assoc, hu]) ({ P := a'.P, j := a'.j, p := a'.p, fac := afac } : Model ((𝟙 W' ≫ b) ≫ u)) ha') := by
  haveI : IsFinite (openFiniteModel (𝟙 W') b).p := (inferInstance : IsFinite b)
  haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
  have hk := (finiteChart_modelTrace_corner ℓ hℓ d (𝟙 W' ≫ b) (openFiniteModel (𝟙 W') b) hbproj
    ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj hdf
    ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj u hu a ha
    ({ P := a'.P, j := a'.j, p := a'.p, fac := afac } : Model ((𝟙 W' ≫ b) ≫ u)) ha')
  exact kcNatHyp_of_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk

end WeilConjectures.Etale
end

end

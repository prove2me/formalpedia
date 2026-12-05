-- Prove2me | solution 1 for WeilConjectures.Etale.shriekCartesianIso_paste_vert
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:26:57.310155+00:00
-- url     : https://prove2.me/submissions/170498ce-51ce-4dc2-bafd-80966a9faa40

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_c5.hex_b9.Thm_WeilConjectures_TraceFormula_Glue_conj_eq_of_unit
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekCartesianIso_paste_vert`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
namespace WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

section
variable {X Y Z : Scheme.{0}}
  (f : X ⟶ Y)

theorem push_map_app {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) (V : (SmallEtaleSite Y)ᵒᵖ) :
    ((smallEtalePushforward f).map φ).hom.app V = φ.hom.app (op ((smallEtaleBaseChange f).obj V.unop)) := rfl
end

variable {X X' X'' Y Y' Y'' : Scheme.{0}}
  {f : Y ⟶ X}

end WeilConjectures.Etale
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Conj

variable {C D : Type*} [Category C] [Category D]

theorem conj_leftAdjointUniq_ofNatIsoRight {F F' : C ⥤ D} {G G' : D ⥤ C} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G') (e : G' ≅ G) :
    conjugateEquiv adj2 adj1 (adj1.leftAdjointUniq (adj2.ofNatIsoRight e)).hom = e.hom := by
  apply conj_eq_of_unit
  intro c
  rw [Adjunction.unit_leftAdjointUniq_hom_app, unit_ofNatIsoRight_app]

end Conj

local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

open ParallelComponents.Pasting
open WeilConjectures.TraceFormula.Glue (conj_leftAdjointUniq_ofNatIsoRight)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

section Conj

variable {C D : Type*} [Category C] [Category D]

variable {A B E F₀ : Type*} [Category A] [Category B] [Category E] [Category F₀]

theorem conj_associator_inv {L₀₁ : A ⥤ B} {R₁₀ : B ⥤ A} {L₁₂ : B ⥤ E} {R₂₁ : E ⥤ B}
    {L₂₃ : E ⥤ F₀} {R₃₂ : F₀ ⥤ E} (adj₀₁ : L₀₁ ⊣ R₁₀) (adj₁₂ : L₁₂ ⊣ R₂₁)
    (adj₂₃ : L₂₃ ⊣ R₃₂) :
    conjugateEquiv ((adj₀₁.comp adj₁₂).comp adj₂₃) (adj₀₁.comp (adj₁₂.comp adj₂₃))
      (Functor.associator _ _ _).inv = (Functor.associator _ _ _).inv := by
  rw [← cancel_mono (Functor.associator R₃₂ R₂₁ R₁₀).hom, Iso.inv_hom_id,
    ← conjugateEquiv_associator_hom adj₀₁ adj₁₂ adj₂₃, conjugateEquiv_comp, Iso.hom_inv_id,
    conjugateEquiv_id]

end Conj

section Basic

theorem conj_shriekCartesianIso {U X Y P : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (f : Y ⟶ X)
    (p : P ⟶ U) (j' : P ⟶ Y) [IsOpenImmersion j'] (H : IsPullback p j' j f) :
    conjugateEquiv ((𝒜 p).comp (shriekAdj j')) ((shriekAdj j).comp (𝒜 f))
      (shriekCartesianIso j f p j' H).hom = (restrCartesianPushforwardIso j f p j' H).inv := by
  unfold shriekCartesianIso
  exact (conj_leftAdjointUniq_ofNatIsoRight _ _ _).trans (Iso.symm_hom _)

end Basic

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (F' : Ub' ⟶ Ub')

end Setting

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (F' : Ub' ⟶ Ub')

end Setting2

section Geom

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

end Geom

section LambdaForget

section PhiLambda

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambda

section PhiLambdaCoh

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (F' : Ub' ⟶ Ub')

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

variable (iU' : Ub' ⟶ Xb)
  [IsOpenImmersion iU']

end PhiLambdaGen

section OpenSide

variable {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U U' : Scheme.{0}}
  (c : X ⟶ Spec (.of κ))
  (jX : U ⟶ X)
  [IsOpenImmersion jX]
  (j' : U' ⟶ U)
  [IsOpenImmersion j']

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {U X Y P : Scheme.{0}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X)
  (p : P ⟶ U) (j' : P ⟶ Y) [Etale j'] (H : IsPullback p j' j f)

theorem restrCart_inv_app (G : SmallEtaleAbelianSheaf Y) (W : (SmallEtaleSite U)ᵒᵖ) :
    ((restrCartesianPushforwardIso j f p j' H).inv.app G).hom.app W =
      G.obj.map ((shriekCartesianSiteIso j f p j' H).inv.app W.unop).op := rfl

theorem restr_map_app {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) (W : (SmallEtaleSite U)ᵒᵖ) :
    ((restr j).map φ).hom.app W = φ.hom.app (op ((etaleMap j).obj W.unop)) := rfl

end

variable {U X Y₁ Y₂ P₁ P₂ : Scheme.{0}}
  {j : U ⟶ X}
  [Etale j]
  {j₂ : P₂ ⟶ Y₂}
  [Etale j₂]
  {j₁ : P₁ ⟶ Y₁}
  [Etale j₁]

end WeilConjectures.CurveTrace.ParallelComponents.Pasting
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso restrCartesianPushforwardIso restrCart_inv_app restr_map_app)
open WeilConjectures.CurveTrace.PullbackCoh (conj_shriekCartesianIso conj_associator_inv)


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

section Collage

variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C] [Category* A']
  [Category* B'] [Category* C'] [Abelian A] [Abelian B] [Abelian C] [Abelian A'] [Abelian B']
  [Abelian C'] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [HasDerivedCategory A'] [HasDerivedCategory B'] [HasDerivedCategory C']
  {J : A ⥤ B} {K : B ⥤ C} {JK : A ⥤ C} {J' : A' ⥤ B'} {K' : B' ⥤ C'} {JK' : A' ⥤ C'}
  {u : A ⥤ A'} {p : B ⥤ B'} {x : C ⥤ C'}
  [J.Additive] [K.Additive] [JK.Additive] [J'.Additive] [K'.Additive] [JK'.Additive]
  [u.Additive] [p.Additive] [x.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J] [PreservesFiniteLimits K]
  [PreservesFiniteColimits K] [PreservesFiniteLimits JK] [PreservesFiniteColimits JK]
  [PreservesFiniteLimits J'] [PreservesFiniteColimits J'] [PreservesFiniteLimits K']
  [PreservesFiniteColimits K'] [PreservesFiniteLimits JK'] [PreservesFiniteColimits JK']
  [PreservesFiniteLimits u] [PreservesFiniteColimits u] [PreservesFiniteLimits p]
  [PreservesFiniteColimits p] [PreservesFiniteLimits x] [PreservesFiniteColimits x]

end Collage

section Symetrie

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

end Symetrie

end WeilConjectures.Homological

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

section Faisceaux

variable {U P X U' P' X' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {jP : P ⟶ X}
  [IsOpenImmersion jP] {j' : U' ⟶ P'} [IsOpenImmersion j'] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {vU : U' ⟶ U} {vP : P' ⟶ P} {vX : X' ⟶ X}

private theorem conj_shriekCompIso_hom {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (k : X ⟶ Y) [IsOpenImmersion k] :
    conjugateEquiv ((shriekAdj j).comp (shriekAdj k)) (shriekAdj (j ≫ k)) (shriekCompIso j k).hom =
      (restrCompIso j k).inv := by
  unfold shriekCompIso
  exact (WeilConjectures.TraceFormula.Glue.conj_leftAdjointUniq_ofNatIsoRight _ _ _).trans (Iso.symm_hom _)

private theorem conj_shriekCompIso_inv' {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (k : X ⟶ Y) [IsOpenImmersion k] :
    conjugateEquiv (shriekAdj (j ≫ k)) ((shriekAdj j).comp (shriekAdj k)) (shriekCompIso j k).inv =
      (restrCompIso j k).hom := by
  rw [← cancel_mono (restrCompIso j k).inv, Iso.hom_inv_id, ← conj_shriekCompIso_hom,
    conjugateEquiv_comp, Iso.hom_inv_id, conjugateEquiv_id]

/-- The base change isomorphism of $j_!$ on sheaves is transitive for vertical pasting -/
theorem _root_.solution (hj : IsPullback vU j' j vP) (hP : IsPullback vP jP' jP vX) :
    (shriekCartesianIso (j ≫ jP) vX vU (j' ≫ jP') (hj.paste_vert hP)).hom =
      Functor.whiskerRight (shriekCompIso j jP).hom (smallEtalePullback vX) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (shriek j) (shriekCartesianIso jP vX vP jP' hP).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (shriekCartesianIso j vP vU j' hj).hom (shriek jP') ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (smallEtalePullback vU) (shriekCompIso j' jP').inv := by
  apply (conjugateEquiv ((𝒜 vU).comp (shriekAdj (j' ≫ jP')))
    ((shriekAdj (j ≫ jP)).comp (𝒜 vX))).injective
  rw [conj_shriekCartesianIso,
    ← conjugateEquiv_comp _ (((shriekAdj j).comp (shriekAdj jP)).comp (𝒜 vX)) _,
    ← conjugateEquiv_comp _ ((shriekAdj j).comp ((shriekAdj jP).comp (𝒜 vX))) _,
    ← conjugateEquiv_comp _ ((shriekAdj j).comp ((𝒜 vP).comp (shriekAdj jP'))) _,
    ← conjugateEquiv_comp _ (((shriekAdj j).comp (𝒜 vP)).comp (shriekAdj jP')) _,
    ← conjugateEquiv_comp _ (((𝒜 vU).comp (shriekAdj j')).comp (shriekAdj jP')) _,
    ← conjugateEquiv_comp _ ((𝒜 vU).comp ((shriekAdj j').comp (shriekAdj jP'))) _,
    conjugateEquiv_whiskerLeft, conj_shriekCompIso_inv', conjugateEquiv_associator_hom,
    conjugateEquiv_whiskerRight, conj_shriekCartesianIso, conj_associator_inv,
    conjugateEquiv_whiskerLeft, conj_shriekCartesianIso, conjugateEquiv_associator_hom,
    conjugateEquiv_whiskerRight, conj_shriekCompIso_hom]
  ext G : 2
  ext W : 3
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.comp_id,
    ObjectProperty.FullSubcategory.comp_hom, restrCart_inv_app, restr_map_app,
    WeilConjectures.Etale.push_map_app]
  change G.obj.map _ = G.obj.map _ ≫ G.obj.map _ ≫ G.obj.map _ ≫ G.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp, Functor.op_map]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left,
    MorphismProperty.Comma.comp_left]
  simp only [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso,
    NatIso.ofComponents_inv_app, etaleMap_map_left, etaleMapCompIso,
    MorphismProperty.Over.isoMk_inv_left]
  simp only [NatTrans.op_app, Quiver.Hom.unop_op, NatIso.ofComponents_hom_app,
    NatIso.ofComponents_inv_app, MorphismProperty.Over.isoMk_hom_left,
    MorphismProperty.Over.isoMk_inv_left, Iso.refl_hom, Iso.refl_inv,
    MorphismProperty.Over.pullback_map_left]
  simp only [smallEtaleBaseChange, MorphismProperty.Over.pullback_map_left]
  apply pullback.hom_ext
  · simp
  · rw [← cancel_mono (j' ≫ jP')]
    simp only [Category.assoc, IsPullback.isoPullback_inv_snd]
    rw [← Category.assoc (pullback.snd _ _) j' jP']
    erw [Category.id_comp, IsPullback.isoPullback_inv_snd_assoc, IsPullback.isoPullback_inv_snd]
    simp

end Faisceaux

end WeilConjectures.Etale
end

end

-- Prove2me | solution 1 for WeilConjectures.Etale.traceDefect_refl
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:06:14.110409+00:00
-- url     : https://prove2.me/submissions/a785ae49-8852-476e-9349-5d7937875fab

import Mathlib
import Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Definitions.hex_6c.hex_5b.Def_WeilConjectures_PoincareDuality_TraceFKEtaleAugmentationAdjunctionCore
import Definitions.hex_20.hex_aa.Def_WeilConjectures_Etale_ModelPrecompHeavy
import Theorems.hex_84.hex_e7.Thm_WeilConjectures_Etale_shriekCompIso_id_left

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.traceDefect_refl`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

lemma pullbackCongr_constIso {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g) (M : Ab.{1}) :
    (pullbackCongr h).hom.app (const B M) ≫ (constIso g M).hom = (constIso f M).hom := by
  subst h
  simp [pullbackCongr]

variable {Z X Y Z₂ : Scheme.{0}}
  (i : Z ⟶ X)
  (i₂ : Z₂ ⟶ Y)

variable [IsClosedImmersion i] [IsClosedImmersion i₂]

end WeilConjectures.TraceFormula.Additivity
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat


theorem shriekIdIso_hom_counit (X : Scheme.{0}) (B : SmallEtaleAbelianSheaf X) :
    (shriekIdIso X).hom.app B =
      (shriek (𝟙 X)).map ((restrIdIso X).inv.app B) ≫ (shriekAdj (𝟙 X)).counit.app B := by
  let A := shriekAdj (𝟙 X)
  let C := Adjunction.id.ofNatIsoRight (restrIdIso X).symm
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app A C B
  have hC : C.unit.app B = (restrIdIso X).inv.app B := by
    exact (TraceFormula.Glue.unit_ofNatIsoRight_app Adjunction.id (restrIdIso X).symm B).trans
      (Category.id_comp _)
  rw [hC] at h
  exact ((A.homEquiv B B).symm_apply_apply _).symm.trans
    ((congrArg (A.homEquiv B B).symm h).trans (A.homEquiv_counit B B _))

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.Etale.TraceFlat (shriekIdIso_hom_counit)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem etaleAug_id (X : Scheme.{0}) (A : Ab.{1}) :
    etaleAug (𝟙 X) A = (shriekIdIso X).hom.app (const X A) := by
  have h : constIso (𝟙 X) A = (smallEtalePullbackId X).app (const X A) := by
    ext1
    rw [constIso, smallEtalePullbackConstantIso_id]
    simp
  rw [shriekIdIso_hom_counit, etaleAug, h]
  rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullbackEquivOfIso pullbackCongr pullbackCongr_constIso)

namespace WeilConjectures.PoincareDuality.TraceFK

theorem etaleAug_pullbackEquiv_counit_app {U V : Scheme.{0}} (e : U ≅ V)
    (F : SmallEtaleAbelianSheaf V) :
    (pullbackEquivOfIso e).toAdjunction.counit.app F =
      ((smallEtalePullbackComp e.inv e.hom).symm ≪≫
        pullbackCongr e.inv_hom_id ≪≫ smallEtalePullbackId V).hom.app F := by
  exact AugmentationAdjunction.equivalence_mk_counit_app
    (smallEtalePullback e.inv) (smallEtalePullback e.hom)
    ((smallEtalePullbackId U).symm ≪≫ pullbackCongr e.hom_inv_id.symm ≪≫
      smallEtalePullbackComp e.hom e.inv)
    ((smallEtalePullbackComp e.inv e.hom).symm ≪≫
      pullbackCongr e.inv_hom_id ≪≫ smallEtalePullbackId V) F

theorem etaleAug_pullbackEquiv_const_counit {U V : Scheme.{0}} (e : U ≅ V)
    (M : Ab.{1}) :
    (pullbackEquivOfIso e).toAdjunction.counit.app (const V M) =
      (smallEtalePullback e.inv).map (constIso e.hom M).hom ≫ (constIso e.inv M).hom := by
  have hid : (constIso (𝟙 V) M).hom =
      (smallEtalePullbackId V).hom.app (const V M) := by
    rw [constIso, smallEtalePullbackConstantIso_id]
    rfl
  rw [etaleAug_pullbackEquiv_counit_app]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  rw [← hid, pullbackCongr_constIso]
  exact constIso_comp_hom e.hom e.inv M

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullbackEquivOfIso shriekIsoOfIso)

namespace WeilConjectures.PoincareDuality.TraceFK

theorem shriekIsoOfIso_const_aug {U V : Scheme.{0}} (e : U ≅ V) (M : Ab.{1}) :
    (shriekIsoOfIso e).hom.app (const U M) ≫ (constIso e.inv M).hom =
      etaleAug e.hom M := by
  let r := restrIsoPullback e.hom
  let q := (pullbackEquivOfIso e).toAdjunction
  let v := (restrConstIso e.hom M).inv
  have hm : (constIso e.inv M).hom =
      (smallEtalePullback e.inv).map (v ≫ r.hom.app (const V M)) ≫
        q.counit.app (const V M) := by
    change (constIso e.inv M).hom =
      (smallEtalePullback e.inv).map
        (((constIso e.hom M).inv ≫ r.inv.app (const V M)) ≫ r.hom.app (const V M)) ≫
        q.counit.app (const V M)
    rw [Category.assoc, r.inv_hom_id_app, Category.comp_id,
      etaleAug_pullbackEquiv_const_counit,
      ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  exact AugmentationAdjunction.leftAdjointUniq_counit_factor
    (shriekAdj e.hom) q r v (constIso e.inv M).hom hm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective shriekIsoOfIso)
open WeilConjectures.PoincareDuality.TraceFK (relativeAffineSpaceTop Model higherShriekConstSourceIso etaleAug shriekIsoOfIso_const_aug etaleAug_id)
open WeilConjectures.PoincareDuality (CurveTr.Dsh CurveTr.Lseq)

namespace WeilConjectures.Etale.BC9c4

set_option backward.isDefEq.respectTransparency.types false in

private theorem sourceIso_hom_app_raw (ℓ : ℕ) [Fact ℓ.Prime] {X Y P S : Scheme.{0}} (e : X ≅ Y)
    (j : Y ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (n ν : ℕ) :
    (higherShriekConstSourceIso ℓ e j p n).hom.app ν =
      (higherDirectImage p n).map ((shriekCompIso e.hom j).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (higherDirectImage p n).map
          ((shriek j).map
            ((shriekIsoOfIso e).hom.app
              ((WeilConjectures.PoincareDuality.TraceFK.Const X).obj ((CurveTr.Lseq ℓ).obj ν)))) ≫
        (higherDirectImage p n).map
          ((shriek j).map ((smallEtalePullbackConstantIso e.inv).hom.app ((CurveTr.Lseq ℓ).obj ν))) := by
  simp only [higherShriekConstSourceIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Functor.map_comp, Functor.comp_map]

private theorem app_Const {D : Type*} [Category* D] {X : Scheme.{0}}
    {F G : SmallEtaleAbelianSheaf X ⥤ D} (α : F ⟶ G) (L : Ab.{1}) :
    α.app ((WeilConjectures.PoincareDuality.TraceFK.Const X).obj L) = α.app (const X L) := rfl

private theorem app_Dsh {D : Type*} [Category* D] (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}}
    {F G : SmallEtaleAbelianSheaf X ⥤ D} (α : F ⟶ G) (ν : ℕ) :
    α.app ((CurveTr.Dsh ℓ X).obj ν) = α.app (const X ((CurveTr.Lseq ℓ).obj ν)) := rfl

private theorem constantIso_app_hom {X Y : Scheme.{0}} (e : X ≅ Y) (L : Ab.{1}) :
    (smallEtalePullbackConstantIso e.inv).hom.app L = (constIso e.inv L).hom := rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem sourceIso_hom_app (ℓ : ℕ) [Fact ℓ.Prime] {X Y P S : Scheme.{0}} (e : X ≅ Y)
    (j : Y ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (n ν : ℕ) :
    (higherShriekConstSourceIso ℓ e j p n).hom.app ν =
      (higherDirectImage p n).map
        ((shriekCompIso e.hom j).hom.app (const X ((CurveTr.Lseq ℓ).obj ν)) ≫
          (shriek j).map (etaleAug e.hom ((CurveTr.Lseq ℓ).obj ν))) := by
  rw [sourceIso_hom_app_raw, app_Dsh ℓ (shriekCompIso e.hom j).hom,
    app_Const (shriekIsoOfIso e).hom, constantIso_app_hom, ← shriekIsoOfIso_const_aug,
    Functor.map_comp, Functor.map_comp, Functor.map_comp]

private theorem higher_congr (ℓ : ℕ) [Fact ℓ.Prime] {X P S : Scheme.{0}} {j₁ j₂ : X ⟶ P}
    [IsOpenImmersion j₁] [IsOpenImmersion j₂] (p : P ⟶ S) (n : ℕ) (h : j₁ = j₂) :
    CurveTr.Dsh ℓ X ⋙ RfShriek.higher j₁ p n = CurveTr.Dsh ℓ X ⋙ RfShriek.higher j₂ p n := by
  subst h; rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem sourceIso_refl (ℓ : ℕ) [Fact ℓ.Prime] {X P S : Scheme.{0}} (j : X ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ S) (n : ℕ) :
    (higherShriekConstSourceIso ℓ (Iso.refl X) j p n).hom =
      eqToHom (higher_congr ℓ p n (Category.id_comp j)) := by
  refine NatTrans.ext (funext fun ν ↦ ?_)
  rw [eqToHom_app, sourceIso_hom_app]
  have hc := congrArg (fun α ↦ α.app (const X ((CurveTr.Lseq ℓ).obj ν))) (shriekCompIso_id_left j)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Category.comp_id, eqToHom_app] at hc
  rw [← etaleAug_id] at hc
  exact (congrArg (higherDirectImage p n).map hc).trans (eqToHom_map _ _)

set_option backward.isDefEq.respectTransparency.types false in

private theorem relTop_congr_j (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p) (j₁ : Spec (.of (MvPolynomial (Fin d) A)) ⟶ C.P)
    [IsOpenImmersion j₁] (h : j₁ = C.j)
    (fac₁ : j₁ ≫ C.p = Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))) :
    (relativeAffineSpaceTop ℓ hℓ A d ⟨C.P, j₁, C.p, fac₁⟩ hC).hom =
      eqToHom (higher_congr ℓ C.p (2 * d) h) ≫ (relativeAffineSpaceTop ℓ hℓ A d C hC).hom := by
  subst h
  exact (Category.id_comp _).symm

end WeilConjectures.Etale.BC9c4

namespace WeilConjectures.Etale

open BC9c4

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace defect of the identity is trivial -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (e : Spec (.of (MvPolynomial (Fin d) A)) ≅ Spec (.of (MvPolynomial (Fin d) A)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))
    (h : e = Iso.refl _) :
    traceDefect ℓ hℓ A d C hC e he = 𝟙 _ := by
  subst h
  have hR := relTop_congr_j ℓ hℓ A d C hC ((Iso.refl _).hom ≫ C.j) (Category.id_comp C.j)
    (modelPrecomp C (Iso.refl _) he).fac
  unfold traceDefect
  rw [sourceIso_refl, Iso.inv_comp_eq, Category.comp_id]
  exact hR.symm

end WeilConjectures.Etale
end

end

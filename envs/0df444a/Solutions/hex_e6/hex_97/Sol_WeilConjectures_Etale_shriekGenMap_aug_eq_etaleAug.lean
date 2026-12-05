-- Prove2me | solution 1 for WeilConjectures.Etale.shriekGenMap_aug_eq_etaleAug
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:57.748618+00:00
-- url     : https://prove2.me/submissions/09ad52df-4c5f-413e-b381-c4244c3fdd9f

import Mathlib
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_d0.hex_40.Thm_WeilConjectures_PoincareDuality_TraceFK_etaleAug_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekGenMap_aug_eq_etaleAug`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem etaleAug_eSec_at_term {V U : Scheme.{0}} (a : V ⟶ U) [Etale a] (N : ℕ) :
    (etaleAug a (zmodAb N)).hom.app (op ((etaleMap a).obj (termObj V)))
      (eSec' (Scheme.Etale.mk a) N) =
      cst (zmodAb N) ((etaleMap a).obj (termObj V)) (ULift.up 1) := by
  let A := zmodAb N
  let G := const U A
  let C := constantSheafAdj (smallEtaleSiteTopology V) Ab.{1} (termIsTerminal V)
  refine (app_eSec' (V := Scheme.Etale.mk a) (N := N) (G := G) (etaleAug a A)).trans ?_
  change (C.homEquiv A ((restr a).obj G)
    ((shriekAdj a).homEquiv _ _ (etaleAug a A))) (ULift.up 1) = _
  have hm : (shriekAdj a).homEquiv _ _ (etaleAug a A) = (restrConstIso a A).inv := by
    apply (Equiv.eq_symm_apply _).1
    rw [Adjunction.homEquiv_counit]
    rfl
  rw [hm, Adjunction.homEquiv_unit C]
  exact restrConstIso_inv_cst a A (termObj V) (ULift.up 1)

set_option backward.isDefEq.respectTransparency.types false in

theorem etaleAug_eSec {V U : Scheme.{0}} (a : V ⟶ U) [Etale a] (N : ℕ) :
    (etaleAug a (zmodAb N)).hom.app (op (Scheme.Etale.mk a))
      (eSec (Scheme.Etale.mk a) N) = cst (zmodAb N) (Scheme.Etale.mk a) (ULift.up 1) := by
  let A := zmodAb N
  let G := const U A
  let e := isoTop (Scheme.Etale.mk a)
  apply (ConcreteCategory.bijective_of_isIso (G.obj.map e.hom.op)).1
  exact (app_eSec'_eq (V := Scheme.Etale.mk a) (N := N) (G := G)
    (etaleAug a A)).symm.trans
      ((etaleAug_eSec_at_term a N).trans (cst_map A e.hom (ULift.up 1)).symm)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section GenNat

variable {U V : Scheme.{0}} (g : V ⟶ U) [AlgebraicGeometry.Etale g] (N : ℕ)

lemma restrCompIso_inv_app_apply {W : Scheme.{0}} (a : W ⟶ V) [AlgebraicGeometry.Etale a]
    (F : SmallEtaleAbelianSheaf U) (T : W.Etale)
    (x : ToType (F.obj.obj (op ((etaleMap g).obj ((etaleMap a).obj T))))) :
    ((restrCompIso a g).inv.app F).hom.app (op T) x =
      F.obj.map ((etaleMapCompIso a g).hom.app T).op x := rfl

lemma genShriekIso_eSec (A : V.Etale) :
    (genShriekIso g N A).hom.hom.app (op ((etaleMap g).obj A)) (eSec ((etaleMap g).obj A) N) =
      ((shriekAdj g).unit.app (genSheaf A N)).hom.app (op A) (eSec A N) := by
  have hU : (shriekAdj (A.hom ≫ g)).unit.app (const A.left (zmodAb N)) ≫
      (restr (A.hom ≫ g)).map (genShriekIso g N A).hom =
      (((shriekAdj A.hom).comp (shriekAdj g)).ofNatIsoRight (restrCompIso A.hom g).symm).unit.app
        (const A.left (zmodAb N)) :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ _
  rw [TraceFormula.Glue.unit_ofNatIsoRight_app, Adjunction.comp_unit_app] at hU
  have h1 := congrArg (fun φ ↦ φ.hom.app (op (termObj A.left))
    ((cAdj A).unit.app (zmodAb N) (ULift.up 1))) hU
  change (genShriekIso g N A).hom.hom.app
      (op ((etaleMap ((etaleMap g).obj A).hom).obj (termObj ((etaleMap g).obj A).left)))
      (eSec' ((etaleMap g).obj A) N) =
    ((restrCompIso A.hom g).inv.app ((shriek g).obj (genSheaf A N))).hom.app (op (termObj A.left))
      (((shriekAdj g).unit.app (genSheaf A N)).hom.app
        (op ((etaleMap A.hom).obj (termObj A.left))) (eSec' A N)) at h1
  rw [restrCompIso_inv_app_apply] at h1
  have hmor : ((etaleMapCompIso A.hom g).hom.app (termObj A.left)).op ≫
      (isoTop ((etaleMap g).obj A)).inv.op = ((etaleMap g).map (isoTop A).inv).op := by
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    simp [isoTop, etaleMapCompIso]
    rfl
  rw [eSec, eSec, NatTrans.naturality_apply, h1]
  erw [NatTrans.naturality_apply ((shriekAdj g).unit.app (genSheaf A N)).hom]
  change _ = ((shriek g).obj (genSheaf A N)).obj.map ((etaleMap g).map (isoTop A).inv).op
    (((shriekAdj g).unit.app (genSheaf A N)).hom.app (op ((etaleMap A.hom).obj (termObj A.left)))
      (eSec' A N))
  rw [← hmor, Functor.map_comp, ConcreteCategory.comp_apply]
  rfl

lemma genHomOf_etaleMap {A B : V.Etale} (m : A ⟶ B) :
    genHomOf N ((etaleMap g).map m) ≫ (genShriekIso g N B).hom =
      (genShriekIso g N A).hom ≫ (shriek g).map (genHomOf N m) := by
  apply hom_ext_eSec
  change (genShriekIso g N B).hom.hom.app _ ((genHomOf N ((etaleMap g).map m)).hom.app _
      (eSec _ N)) = ((shriek g).map (genHomOf N m)).hom.app _
      ((genShriekIso g N A).hom.hom.app _ (eSec _ N))
  rw [genHomOf_app_eSec, NatTrans.naturality_apply, genShriekIso_eSec, genShriekIso_eSec]
  have hu := congrArg (fun φ ↦ φ.hom.app (op A) (eSec A N))
    ((shriekAdj g).unit_naturality (genHomOf N m))
  change ((shriek g).map (genHomOf N m)).hom.app (op ((etaleMap g).obj A))
      (((shriekAdj g).unit.app (genSheaf A N)).hom.app (op A) (eSec A N)) =
    ((shriekAdj g).unit.app (genSheaf B N)).hom.app (op A)
      ((genHomOf N m).hom.app (op A) (eSec A N)) at hu
  rw [genHomOf_app_eSec] at hu
  erw [NatTrans.naturality_apply ((shriekAdj g).unit.app (genSheaf B N)).hom] at hu
  exact hu.symm

end GenNat

section Decomp

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma shriekGenObjHom_eq {U V₁ W : Scheme.{0}} (g : V₁ ⟶ U) [AlgebraicGeometry.Etale g]
    (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] :
    shriekGenObjHom g h = (etaleMap g).map (overObjHom h) ≫ (termIso g).hom := by
  apply MorphismProperty.Over.Hom.ext
  exact (Category.comp_id h).symm

end Decomp

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.FundSucc.RestrConst

variable {W V : Scheme.{0}} (b : W ⟶ V) (A : Ab.{1})

set_option backward.isDefEq.respectTransparency.types false in
private theorem betaConst_top_cst (x : A) :
    (betaConst b A).hom.app (op (⊤_ SmallEtaleSite V)) (cst A (⊤_ _) x) =
      cst A ((smallEtaleBaseChange b).obj (⊤_ _)) x := by
  let e := PreservesTerminal.iso (smallEtaleBaseChange b)
  let G := const W A
  have h := ConcreteCategory.congr_hom (betaConst_unit b A) x
  rw [ConcreteCategory.comp_apply, constAdj_homEquiv_apply, tsIso_app,
    ← Adjunction.homEquiv_id, constAdj_homEquiv_apply] at h
  have hh : G.obj.map e.inv.op
      ((betaConst b A).hom.app (op (⊤_ SmallEtaleSite V)) (cst A (⊤_ _) x)) =
      cst A (⊤_ SmallEtaleSite W) x := by
    exact h
  apply (ConcreteCategory.bijective_of_isIso (G.obj.map e.inv.op)).1
  exact hh.trans (cst_map A e.inv x).symm

variable [Etale b]

set_option backward.isDefEq.respectTransparency.types false in
private theorem betaConst_eq_restr_unit :
    betaConst b A =
      (restrAdj b).unit.app (const V A) ≫ (smallEtalePushforward b).map (restrConstIso b A).hom := by
  change (smallEtalePullbackPushforwardAdjunction b).homEquiv _ _ (constIso b A).hom = _
  rw [Adjunction.homEquiv_unit]
  have h := Adjunction.unit_leftAdjointUniq_hom_app (restrAdj b)
    (smallEtalePullbackPushforwardAdjunction b) (const V A)
  rw [← h]
  simp only [restrConstIso, Iso.trans_hom, Functor.map_comp, Category.assoc, restrIsoPullback]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem restrConstIso_bc_top (x : A) :
    (restrConstIso b A).hom.hom.app (op ((smallEtaleBaseChange b).obj (⊤_ SmallEtaleSite V)))
      (cst A ((etaleMap b).obj ((smallEtaleBaseChange b).obj (⊤_ _))) x) =
      cst A ((smallEtaleBaseChange b).obj (⊤_ _)) x := by
  let T := (⊤_ SmallEtaleSite V)
  let ψ := (restrConstIso b A).hom
  have h := congrArg (fun f ↦ f.hom.app (op T) (cst A T x)) (betaConst_eq_restr_unit b A)
  change _ = ψ.hom.app (op ((smallEtaleBaseChange b).obj T))
    ((const V A).obj.map ((etaleMapAdj b).counit.app T).op (cst A T x)) at h
  exact (congrArg (ψ.hom.app (op ((smallEtaleBaseChange b).obj T)))
    (cst_map A ((etaleMapAdj b).counit.app T) x)).symm.trans
      (h.symm.trans (betaConst_top_cst b A x))

set_option backward.isDefEq.respectTransparency.types false in

theorem restrConstIso_cst (T : SmallEtaleSite W) (x : A) :
    (restrConstIso b A).hom.hom.app (op T) (cst A ((etaleMap b).obj T) x) = cst A T x := by
  let T₀ := (smallEtaleBaseChange b).obj (⊤_ SmallEtaleSite V)
  let ρ := (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange b) (⊤_ SmallEtaleSite V)).from T
  let ψ := (restrConstIso b A).hom
  have h := NatTrans.naturality_apply ψ.hom ρ.op (cst A ((etaleMap b).obj T₀) x)
  change ψ.hom.app (op T)
      ((const V A).obj.map ((etaleMap b).map ρ).op (cst A ((etaleMap b).obj T₀) x)) =
    (const W A).obj.map ρ.op (ψ.hom.app (op T₀) (cst A ((etaleMap b).obj T₀) x)) at h
  rw [cst_map, restrConstIso_bc_top b A x, cst_map] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in

theorem restrConstIso_inv_cst (T : SmallEtaleSite W) (x : A) :
    (restrConstIso b A).inv.hom.app (op T) (cst A T x) =
      cst A ((etaleMap b).obj T) x := by
  let e := restrConstIso b A
  have h := congrArg (fun f ↦ f.hom.app (op T) (cst A ((etaleMap b).obj T) x)) e.hom_inv_id
  change e.inv.hom.app (op T) (e.hom.hom.app (op T) (cst A ((etaleMap b).obj T) x)) =
    cst A ((etaleMap b).obj T) x at h
  rw [restrConstIso_cst b A] at h
  exact h

end WeilConjectures.PoincareDuality.FundSucc.RestrConst
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Loc

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S)

variable [Etale τ] [QuasiCompact fbar] [QuasiSeparated fbar]

end Loc

section LocUse

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

end LocUse

section Gen

variable (ℓ : ℕ) [Fact ℓ.Prime] {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j]
  (fbar : P ⟶ S) {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

end Gen

section Factor

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Counit

open TorsionColim Opposite

lemma genTermIso_eSec (T : Scheme.{0}) (N : ℕ) :
    (genTermIso T N).hom.hom.app (op (termObj T)) (eSec (termObj T) N) =
      cst (zmodAb N) (termObj T) (ULift.up 1) := by
  let V := termObj T
  let κ : genSheaf V N ⟶ const T (zmodAb N) := (genTermIso T N).hom
  have h1 : (shriekAdj V.hom).unit.app (const V.left (zmodAb N)) ≫ (restr V.hom).map κ =
      (RestrConst.restrConstIso V.hom (zmodAb N)).inv :=
    ((shriekAdj V.hom).homEquiv_unit (f := κ)).symm.trans (Equiv.apply_symm_apply _ _)
  have h2 := congrArg
    (fun f ↦ f.hom.app (op (termObj V.left)) (cst (zmodAb N) (termObj V.left) (ULift.up 1))) h1
  change κ.hom.app (op ((etaleMap V.hom).obj (termObj V.left))) (eSec' V N) =
    (RestrConst.restrConstIso V.hom (zmodAb N)).inv.hom.app (op (termObj V.left))
      (cst (zmodAb N) (termObj V.left) (ULift.up 1)) at h2
  rw [RestrConst.restrConstIso_inv_cst] at h2
  change κ.hom.app (op V) ((genSheaf V N).obj.map (isoTop V).inv.op (eSec' V N)) = _
  rw [NatTrans.naturality_apply κ.hom, h2, cst_map]

end Counit

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

end Factor

end WeilConjectures.PoincareDuality.FundSucc
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)
open WeilConjectures.Etale.TorsionColim (zmodAb)
open WeilConjectures.Etale.TorsionColim (genSheaf eSec hom_ext_eSec)

namespace RSid

set_option backward.isDefEq.respectTransparency.types false in

theorem c_eq {V W : Scheme.{0}} (g : V ⟶ W) [AlgebraicGeometry.Etale g] (N : ℕ) :
    genHomOf N (overObjHom g) ≫ (genTermIso W N).hom = etaleAug g (zmodAb N) := by
  apply hom_ext_eSec (V := overObj g) (N := N) (G := const W (zmodAb N))
  change (genTermIso W N).hom.hom.app (Opposite.op (overObj g))
      ((genHomOf N (overObjHom g)).hom.app (Opposite.op (overObj g)) (eSec (overObj g) N)) = _
  rw [genHomOf_app_eSec, NatTrans.naturality_apply (genTermIso W N).hom.hom, genTermIso_eSec,
    cst_map]
  exact (WeilConjectures.PoincareDuality.TraceFK.etaleAug_eSec g N).symm

theorem l1 {C : Type*} [Category C] {X Y Z Z' : C} (a : X ⟶ Y) (b : Y ⟶ Z) (s : Z' ≅ Z) :
    (a ≫ b ≫ s.inv) ≫ s.hom = a ≫ b := by simp

theorem l2 {C : Type*} [Category C] {X Y Z : C} (a : X ⟶ Y) (s : Y ≅ Z) :
    (a ≫ s.hom) ≫ s.inv = a := by simp

theorem chain {C : Type*} [Category C] {X0 X1 X1' X2 X3 X3' X4 X5 Y Z : C}
    (M : X0 ⟶ X1) (s : X1 ⟶ X2) (s' : X0 ⟶ X1') (G1 : X1' ⟶ X2) (T : X2 ⟶ X3) (G2 : X1' ⟶ X3)
    (Gt : X3 ⟶ X4) (Go : X1' ⟶ X3') (JC : X3' ⟶ X4) (JT : X4 ⟶ X5) (eJ : X5 ⟶ Z)
    (Ci : X3' ⟶ Y) (eGJ : Y ⟶ Z)
    (h1 : M ≫ s = s' ≫ G1) (h2 : G1 ≫ T = G2) (h3 : G2 ≫ Gt = Go ≫ JC)
    (h4 : JC ≫ JT ≫ eJ = Ci ≫ eGJ) :
    M ≫ s ≫ T ≫ Gt ≫ JT ≫ eJ = (s' ≫ Go ≫ Ci) ≫ eGJ := by
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]
  simp only [Category.assoc]

end RSid

open WeilConjectures WeilConjectures.Etale in

/-- The generator map is the augmentation up to canonical identifications -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {W' W₀' V : Scheme.{0}} (J : W₀' ⟶ W') [AlgebraicGeometry.Etale J]
    (g : V ⟶ W₀') [AlgebraicGeometry.Etale g] (ν : ℕ) :
    ∃ θ : shriekGen ℓ (g ≫ J) ν ≅ (shriek (g ≫ J)).obj (const V (zmodAb.{0} (ℓ ^ (ν + 1)))),
      shriekGenMap ℓ J g ν ≫ (shriekGenIso ℓ J ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso J).inv ≫
          (genShriekIso J (ℓ ^ (ν + 1)) (termObj W₀')).hom ≫
          (shriek J).map (genTermIso W₀' (ℓ ^ (ν + 1))).hom ≫ etaleAug J (zmodAb (ℓ ^ (ν + 1))) =
        θ.hom ≫ etaleAug (g ≫ J) (zmodAb (ℓ ^ (ν + 1))) := by
  have h1 : shriekGenMap ℓ J g ν ≫ (shriekGenIso ℓ J ν).hom =
      (shriekGenIso ℓ (g ≫ J) ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom J g) :=
    RSid.l1 _ _ (shriekGenIso ℓ J ν)
  have h2 : genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom J g) ≫ genHomOf (ℓ ^ (ν + 1)) (termIso J).inv =
      genHomOf (ℓ ^ (ν + 1)) ((etaleMap J).map (overObjHom g)) := by
    rw [genHomOf_comp, shriekGenObjHom_eq]
    exact congrArg _ (RSid.l2 _ _)
  have h3 := genHomOf_etaleMap J (ℓ ^ (ν + 1)) (overObjHom g)
  have h4 : (shriek J).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom g)) ≫
      (shriek J).map (genTermIso W₀' (ℓ ^ (ν + 1))).hom ≫ etaleAug J (zmodAb (ℓ ^ (ν + 1))) =
      ((shriekCompIso g J).app (const V (zmodAb (ℓ ^ (ν + 1))))).inv ≫
        etaleAug (g ≫ J) (zmodAb (ℓ ^ (ν + 1))) := by
    rw [← Functor.map_comp_assoc, RSid.c_eq, ← WeilConjectures.PoincareDuality.TraceFK.etaleAug_comp g J,
      WeilConjectures.PoincareDuality.TraceFK.genTransition, Iso.app_inv, Category.assoc,
      Iso.inv_hom_id_app_assoc]
    rfl
  exact ⟨shriekGenIso ℓ (g ≫ J) ν ≪≫ genShriekIso J (ℓ ^ (ν + 1)) (overObj g) ≪≫
    ((shriekCompIso g J).app (const V (zmodAb (ℓ ^ (ν + 1))))).symm,
    RSid.chain _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4⟩
end

end

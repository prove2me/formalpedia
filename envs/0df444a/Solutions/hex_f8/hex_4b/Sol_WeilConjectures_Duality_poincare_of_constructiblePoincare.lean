-- Prove2me | solution 1 for WeilConjectures.Duality.poincare_of_constructiblePoincare
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T12:11:08.007566+00:00
-- url     : https://prove2.me/submissions/e1031c1b-cb34-463c-bbc6-12367b956dab

import Mathlib
import Definitions.hex_cf.hex_1e.Def_WeilConjectures_Etale_FiniteLocalPresentation_FiniteLocalPresentationPullback
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Definitions.hex_80.hex_6b.Def_WeilConjectures_PoincareDuality_FundSuccFiltration
import Definitions.hex_64.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponentTransitionHeavy
import Definitions.hex_76.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorsHeavy
import Definitions.hex_33.hex_83.Def_WeilConjectures_PoincareDuality_TraceFKOpenHeavy
import Theorems.hex_9c.hex_d2.Thm_WeilConjectures_Etale_EmbedGlobal_exists_epi_genTot_small
import Theorems.hex_82.hex_99.Thm_WeilConjectures_Etale_RfShriek_exists_closure_subscheme
import Theorems.hex_a7.hex_86.Thm_WeilConjectures_Etale_RfShriek_isConstructibleTorsion_shriek_of_isConstructible
import Theorems.hex_6c.hex_60.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_closed
import Theorems.hex_30.hex_e2.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_ell
import Theorems.hex_30.hex_09.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_baseCompactification_prime
import Theorems.hex_5a.hex_a9.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_local_elemFib_prime
import Theorems.hex_b1.hex_ad.Thm_WeilConjectures_PoincareDuality_FundSucc_oneStep
import Theorems.hex_68.hex_17.Thm_WeilConjectures_PoincareDuality_TraceFK_connectedConstUnit_isIso
import Theorems.hex_49.hex_6e.Thm_WeilConjectures_PoincareDuality_exists_finite_cover_ext_shriekGen_eq_zero
import Theorems.hex_b8.hex_eb.Thm_WeilConjectures_PoincareDuality_fundamental_lemma_curve_prime
import Theorems.hex_78.hex_41.Thm_WeilConjectures_PoincareDuality_hc_effaceable
import Theorems.hex_6f.hex_c3.Thm_WeilConjectures_PoincareDuality_shriekGen_torsion
import Theorems.hex_85.hex_97.Thm_WeilConjectures_PoincareDuality_traceDuality_of_generators
import Theorems.hex_aa.hex_83.Thm_WeilConjectures_Etale_relStep_of_chart
import Theorems.hex_63.hex_5f.Thm_WeilConjectures_Etale_HL_hcLerayModel_gen

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Duality.poincare_of_constructiblePoincare`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory

namespace FiniteFields.Etale

open AlgebraicGeometry CategoryTheory.Limits

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem smallEtalePullbackConstantIso_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : Ab.{u + 1}} (α : A ⟶ B) :
    (smallEtalePullback f).map
          ((constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1}).map α) ≫
        (smallEtalePullbackConstantIso f).hom.app B =
      (smallEtalePullbackConstantIso f).hom.app A ≫
        (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).map α :=
  (smallEtalePullbackConstantIso f).hom.naturality α

end FiniteFields.Etale
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

section Core

open WeilConjectures.TraceFormula

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_closedImmersion_PS_of_locallyProjective {K : Type} [Field K] {P : Scheme.{0}}
    (g : P ⟶ Spec (.of K)) (hproj : TraceFormula.Additivity.LocallyProjective K g) :
    ∃ (N : ℕ) (a : P ⟶ Proj.PS K N), IsClosedImmersion a := by
  haveI : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  haveI : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨A, _, -, -, u, hu, N, jP, hjP, hx, -⟩ := hproj (Classical.arbitrary _)

  have hsurj : Function.Surjective u.base := fun y ↦ by
    obtain ⟨z, -⟩ := hx
    exact ⟨z, Subsingleton.elim _ _⟩
  haveI : IsIso u := (isIso_iff_isOpenImmersion_and_surjective u).mpr ⟨hu, ⟨hsurj⟩⟩
  letI : Algebra K A := (Spec.preimage u).hom.toAlgebra
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap K A)) = u := by
    rw [← Spec.map_preimage u]
    rfl
  have h := ProjSpace.isPullback_map K A N
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [hψ]
    infer_instance
  haveI : IsIso (ProjSpace.map K A N) := h.isIso_fst_of_isIso
  haveI := hjP
  exact ⟨N, inv (pullback.snd u g) ≫ jP ≫ ProjSpace.map K A N, inferInstance⟩

end Core

section Absolute

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (g : P ⟶ Spec (.of K)) [IsProper g]

theorem hc_vanishing_field_proj_ell (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ)
    (hd : topologicalKrullDim U ≤ d) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F) (hℓF : ℓ • 𝟙 F = 0)
    (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace g
  haveI : IsNoetherian P := {}
  obtain ⟨N, a, ha⟩ := exists_closedImmersion_PS_of_locallyProjective g hproj
  obtain ⟨Z, ι, hι, hsub, hdimZ⟩ := exists_closure_subscheme j g
  haveI := ha
  haveI := hι
  exact subsingleton_H_shriek_of_closed j ι hsub (ι ≫ a) (hdimZ.trans hd) ℓ hℓ F
    (isConstructibleTorsion_shriek_of_isConstructible j hF) hℓF r hr

theorem hc_vanishing_field_proj (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ)
    (hd : topologicalKrullDim U ≤ d) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  obtain ⟨N, hN⟩ := hN
  exact subsingleton_H_shriek_of_ell j ℓ d
    (fun G hG hℓG r hr ↦ hc_vanishing_field_proj_ell j g hproj d hd ℓ hℓ G hG hℓG r hr)
    N F hF hN r hr

end Absolute

end WeilConjectures.Etale.RfShriek
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

variable {U P S : Scheme.{u}}
  (j : U ⟶ P)
  [IsOpenImmersion j]

theorem hc_vanishing_field {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g]
    (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ) (hd : topologicalKrullDim U ≤ d)
    (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) :=

  hc_vanishing_field_proj j g hproj d hd ℓ hℓ F hF hN r hr

end WeilConjectures.Etale.RfShriek
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

local notation "adj" => smallEtalePullbackPushforwardAdjunction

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

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale
open WeilConjectures.PoincareDuality.ExtQ (iotaQ)

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.PoincareDuality.TraceFK

theorem openTraceQ_iota (ℓ : ℕ) [Fact ℓ.Prime] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] [CompactSpace P] [QuasiSeparatedSpace P]
    (d : ℕ) (T : GeneratorTraces ℓ j d) (ν : ℕ) :
    (compactH j (2 * d)).map ((Const U).map (iotaQ ℓ ν)) ≫ openTraceQ ℓ j d T =
      (openTraceLevels ℓ j d T).app ν ≫ iotaQ ℓ ν :=
  (openTraceColimit ℓ j d).fac
    ((Cocone.precompose (openTraceLevels ℓ j d T)).obj (CurveTr.coconeQ ℓ)) ν

theorem cupHc_mk₀_eq_map (ℓ : ℕ) [Fact ℓ.Prime] {P Z : Scheme.{0}}
    (i : Z ⟶ P) [IsClosedImmersion i]
    {F : SmallEtaleAbelianSheaf (openCompl i).toScheme}
    (u : F ⟶ qSh ℓ (openCompl i).toScheme) (m : ℕ)
    (x : SmallEtaleCohomology P ((shriek (jCompl i)).obj F) m) :
    cupHc ℓ i F m 0 m (add_zero m) x (Ext.mk₀ u) =
      Sheaf.H.map ((shriek (jCompl i)).map u) m x := by
  simp only [cupHc, AddMonoidHom.compl₂_apply, Ext.bilinearComp_apply_apply,
    Functor.mapExtAddHom_apply, Ext.mapExactFunctor_mk₀, Sheaf.H.map_apply]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.Etale.TraceFlat (shriekIdIso_hom_counit)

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

set_option backward.isDefEq.respectTransparency.types false in

theorem etaleAug_id (X : Scheme.{0}) (A : Ab.{1}) :
    etaleAug (𝟙 X) A = (shriekIdIso X).hom.app (const X A) := by
  have h : constIso (𝟙 X) A = (smallEtalePullbackId X).app (const X A) := by
    ext1
    rw [constIso, smallEtalePullbackConstantIso_id]
    simp
  rw [shriekIdIso_hom_counit, etaleAug, h]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

theorem genTransition_id_aug {V U : Scheme.{0}} (a : V ⟶ U) [Etale a] (N : ℕ) :
    genTransition (𝟙 U) a (zmodAb N) ≫ etaleAug (𝟙 U) (zmodAb N) =
      etaleAug (a ≫ 𝟙 U) (zmodAb N) := by
  let A := zmodAb N
  let Q := Scheme.Etale.mk (a ≫ 𝟙 U)
  let W := Scheme.Etale.mk (𝟙 U)
  let f := genTransition (𝟙 U) a A
  let m := genTransitionSiteArrow (𝟙 U) a
  let u := etaleAug (𝟙 U) A
  let G := const U A
  apply hom_ext_eSec (V := Q) (N := N) (G := G)
  change u.hom.app (op Q) (f.hom.app (op Q) (eSec Q N)) = _
  calc
    _ = u.hom.app (op Q) ((genSheaf W N).obj.map m.op (eSec W N)) :=
      congrArg (u.hom.app (op Q)) (genTransition_eSec (𝟙 U) a N)
    _ = G.obj.map m.op (u.hom.app (op W) (eSec W N)) :=
      NatTrans.naturality_apply u.hom m.op (eSec W N)
    _ = G.obj.map m.op (cst A W (ULift.up 1)) :=
      congrArg (G.obj.map m.op) (etaleAug_eSec (𝟙 U) N)
    _ = cst A Q (ULift.up 1) := cst_map A m (ULift.up 1)
    _ = _ := (etaleAug_eSec (a ≫ 𝟙 U) N).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.ExtQ (iotaQ SQ_exact SQ_mono)

namespace WeilConjectures.PoincareDuality.TraceFK

theorem bijective_iotaQ_postcomp (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) (A : Ab.{1})
    (h : ℓ ^ (ν + 1) • 𝟙 A = 0) :
    Function.Bijective (fun f : A ⟶ Lam.{0} ℓ ν ↦ f ≫ iotaQ ℓ ν) := by
  have : Mono (iotaQ ℓ ν) := SQ_mono ℓ ν
  refine ⟨fun _ _ hf ↦ (cancel_mono (iotaQ ℓ ν)).1 hf, ?_⟩
  intro f
  have hf : f ≫ (ℓ ^ (ν + 1) • 𝟙 (qAb ℓ)) = 0 := by
    calc
      _ = (ℓ ^ (ν + 1) • 𝟙 A) ≫ f := by
        rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]
      _ = 0 := by rw [h, zero_comp]
  let s := KernelFork.ofι f hf
  let k := (SQ_exact ℓ ν).fIsKernel
  exact ⟨k.lift s, k.fac s WalkingParallelPair.zero⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem const_map_bijective (V : Scheme.{0}) [ConnectedSpace V] (A B : Ab.{1}) :
    Function.Bijective (fun u : A ⟶ B ↦ (Const V).map u) := by
  let adj := constantSheafAdj (smallEtaleSiteTopology V) Ab.{1} (termIsTerminal V)
  let θ := adj.homEquiv A (const V B)
  let η := adj.unit.app B
  have : IsIso η := connectedConstUnit_isIso V B
  let E := (Iso.refl A).homCongr (asIso η)
  apply (Function.Bijective.of_comp_iff' θ.bijective _).1
  have he : (fun u : A ⟶ B ↦ θ ((Const V).map u)) = ⇑E := by
    funext u
    change adj.homEquiv A (const V B) ((Const V).map u) = 𝟙 A ≫ u ≫ η
    rw [Category.id_comp]
    calc
      _ = adj.homEquiv A (const V B) ((Const V).map u ≫ 𝟙 (const V B)) :=
        congrArg (adj.homEquiv A (const V B)) (Category.comp_id ((Const V).map u)).symm
      _ = u ≫ adj.homEquiv B (const V B) (𝟙 (const V B)) :=
        adj.homEquiv_naturality_left u (𝟙 (const V B))
      _ = _ := congrArg (u ≫ ·) (adj.homEquiv_id B)
  change Function.Bijective (fun u : A ⟶ B ↦ θ ((Const V).map u))
  rw [he]
  exact E.bijective

set_option backward.isDefEq.respectTransparency.types false in
private theorem restrConstIso_naturality {V U : Scheme.{0}} (a : V ⟶ U) [Etale a]
    {A B : Ab.{1}} (u : A ⟶ B) :
    (restr a).map ((Const U).map u) ≫ (restrConstIso a B).hom =
      (restrConstIso a A).hom ≫ (Const V).map u := by
  let R := restrIsoPullback a
  let S := smallEtalePullbackConstantIso a
  have hR := R.hom.naturality ((Const U).map u)
  have hS := smallEtalePullbackConstantIso_naturality a u
  change (restr a).map ((Const U).map u) ≫ R.hom.app (const U B) ≫ S.hom.app B =
    (R.hom.app (const U A) ≫ S.hom.app A) ≫ (Const V).map u
  change (restr a).map ((Const U).map u) ≫ R.hom.app (const U B) =
    R.hom.app (const U A) ≫ (smallEtalePullback a).map ((Const U).map u) at hR
  rw [reassoc_of% hR, hS, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

theorem connectedGeneratorHom_bijective {V U : Scheme.{0}} (a : V ⟶ U) [Etale a]
    [ConnectedSpace V] (A B : Ab.{1}) :
    Function.Bijective (fun u : A ⟶ B ↦ etaleAug a A ≫ (Const U).map u) := by
  let adj := shriekAdj a
  let e := restrConstIso a B
  let θ := (adj.homEquiv (const V A) (const U B)).trans
    ((Iso.refl (const V A)).homCongr e)
  have hm : adj.homEquiv (const V A) (const U A) (etaleAug a A) = (restrConstIso a A).inv := by
    apply (Equiv.eq_symm_apply _).1
    rw [Adjunction.homEquiv_counit]
    rfl
  have he : (fun u : A ⟶ B ↦ θ (etaleAug a A ≫ (Const U).map u)) =
      fun u : A ⟶ B ↦ (Const V).map u := by
    funext u
    change 𝟙 _ ≫ adj.homEquiv _ _ (etaleAug a A ≫ (Const U).map u) ≫ e.hom = _
    rw [Category.id_comp, adj.homEquiv_naturality_right, hm, Category.assoc,
      restrConstIso_naturality a u, Iso.inv_hom_id_assoc]
  apply (Function.Bijective.of_comp_iff' θ.bijective _).1
  change Function.Bijective (fun u : A ⟶ B ↦ θ (etaleAug a A ≫ (Const U).map u))
  rw [he]
  exact const_map_bijective V A B

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

open private WeilConjectures.PoincareDuality.TraceFK.generatorTransport from Definitions.hex_f0.hex_ba.Def_WeilConjectures_PoincareDuality_TraceFKOpenTraceAugmentation

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.ExtQ (iotaQ)

namespace WeilConjectures.PoincareDuality.TraceFK
open private generatorTransport from Definitions.hex_f0.hex_ba.Def_WeilConjectures_PoincareDuality_TraceFKOpenTraceAugmentation

private theorem generatorTransport_aug {V U : Scheme.{0}} {a a' : V ⟶ U} [Etale a] [Etale a']
    (h : a = a') (A : Ab.{1}) :
    (generatorTransport h A).hom ≫ etaleAug a' A = etaleAug a A := by
  subst a'
  exact Category.id_comp _

private theorem generatorTransport_tr (ℓ : ℕ) [Fact ℓ.Prime] {U P V : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (d ν : ℕ) (T : GeneratorTraces ℓ j d)
    {a a' : V ⟶ U} [Etale a] [Etale a'] (h : a = a') :
    (compactH j (2 * d)).map (generatorTransport h (Lam.{0} ℓ ν)).hom ≫ T.tr a' ν =
      T.tr a ν := by
  subst a'
  change (compactH j (2 * d)).map (𝟙 _) ≫ T.tr a ν = T.tr a ν
  rw [(compactH j (2 * d)).map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in
private theorem openTraceLevels_app (ℓ : ℕ) [Fact ℓ.Prime] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (d ν : ℕ) (T : GeneratorTraces ℓ j d) :
    (openTraceLevels ℓ j d T).app ν =
      (compactH j (2 * d)).map ((shriekIdIso U).inv.app (const U (Lam.{0} ℓ ν))) ≫
        T.tr (𝟙 U) ν := by
  simp only [openTraceLevels, NatTrans.comp_app, Functor.whiskerLeft_app,
    Iso.trans_inv, Functor.leftUnitor_inv_app, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Category.id_comp]
  rfl

private theorem aug_trace_assemble {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {a b c d : C} {e : D} (g : a ⟶ b) (f : b ⟶ c) (I : c ≅ d) (u : a ⟶ d)
    (t : H.obj c ⟶ e) (r : H.obj b ⟶ e) (s : H.obj a ⟶ e)
    (hu : g ≫ f ≫ I.hom = u) (hf : H.map f ≫ t = r) (hg : H.map g ≫ r = s) :
    H.map u ≫ H.map I.inv ≫ t = s := by
  have hv : u ≫ I.inv = g ≫ f := by
    rw [← hu, Category.assoc, Category.assoc, I.hom_inv_id, Category.comp_id]
  rw [← H.map_comp_assoc, hv, H.map_comp, Category.assoc, hf, hg]

set_option backward.isDefEq.respectTransparency.types false in

theorem openTraceLevels_aug (ℓ : ℕ) [Fact ℓ.Prime] {U P V : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (d ν : ℕ) (T : GeneratorTraces ℓ j d)
    (a : V ⟶ U) [Etale a] :
    (compactH j (2 * d)).map (etaleAug a (Lam.{0} ℓ ν)) ≫ (openTraceLevels ℓ j d T).app ν =
      T.tr a ν := by
  let A := Lam.{0} ℓ ν
  let H := compactH j (2 * d)
  let g := (generatorTransport (Category.comp_id a).symm A).hom
  let f := genTransition (𝟙 U) a A
  let I := (shriekIdIso U).app (const U A)
  have hf : H.map f ≫ T.tr (𝟙 U) ν = T.tr (a ≫ 𝟙 U) ν := T.transition (𝟙 U) a ν
  have hg : H.map g ≫ T.tr (a ≫ 𝟙 U) ν = T.tr a ν :=
    generatorTransport_tr ℓ j d ν T (Category.comp_id a).symm
  have he : f ≫ I.hom = etaleAug (a ≫ 𝟙 U) A :=
    (congrArg (f ≫ ·) (etaleAug_id U A).symm).trans (genTransition_id_aug a (ℓ ^ (ν + 1)))
  have hu : g ≫ f ≫ I.hom = etaleAug a A :=
    (congrArg (g ≫ ·) he).trans (generatorTransport_aug (Category.comp_id a).symm A)
  exact (congrArg (H.map (etaleAug a A) ≫ ·) (openTraceLevels_app ℓ j d ν T)).trans
    (aug_trace_assemble H g f I (etaleAug a A) _ _ _ hu hf hg)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.PoincareDuality.ExtQ (iotaQ)

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem lam_end_zsmul (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) (u : Lam.{0} ℓ ν ⟶ Lam.{0} ℓ ν) :
    ∃ k : ℤ, u = k • 𝟙 _ := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (u (ULift.up 1)).down
  refine ⟨k, ?_⟩
  apply zmodAb_hom_ext
  apply ULift.ext
  change (u (ULift.up 1)).down = k • (1 : ZMod (ℓ ^ (ν + 1)))
  rw [zsmul_eq_mul, mul_one]
  exact hk.symm

private theorem lam_nsmul_id (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) :
    (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨x⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddCommGrpCat.hom_zero]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (x : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem pairing_eval {C D : Type*} [Category* C] [Category* D] (C₀ : D ⥤ C) (H : C ⥤ D)
    {G : C} {A B : D} (e : G ⟶ C₀.obj A) (b : H.obj (C₀.obj A) ⟶ A)
    (t : H.obj G ⟶ A) (τ : H.obj (C₀.obj B) ⟶ B) (u : A ⟶ A) (i : A ⟶ B)
    (hi : H.map (C₀.map i) ≫ τ = b ≫ i) (hc : H.map (C₀.map u) ≫ b = b ≫ u)
    (he : H.map e ≫ b = t) :
    H.map (e ≫ C₀.map (u ≫ i)) ≫ τ = t ≫ u ≫ i := by
  simp only [C₀.map_comp, H.map_comp, Category.assoc]
  rw [hi, reassoc_of% hc, reassoc_of% he]

set_option backward.isDefEq.respectTransparency.types false in
private theorem openPairing_coeff (ℓ : ℕ) [Fact ℓ.Prime] {U P V : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] [CompactSpace P] [QuasiSeparatedSpace P]
    (d ν : ℕ) (T : GeneratorTraces ℓ j d) (a : V ⟶ U) [Etale a]
    (u : Lam.{0} ℓ ν ⟶ Lam.{0} ℓ ν) :
    (compactH j (2 * d)).map (etaleAug a (Lam.{0} ℓ ν) ≫ (Const U).map (u ≫ iotaQ ℓ ν)) ≫
        openTraceQ ℓ j d T =
      T.tr a ν ≫ u ≫ iotaQ ℓ ν := by
  let H := compactH j (2 * d)
  let C := Const U
  let b : H.obj (C.obj (Lam.{0} ℓ ν)) ⟶ Lam.{0} ℓ ν := (openTraceLevels ℓ j d T).app ν
  have : H.Additive := inferInstanceAs
    ((shriek j ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)).Additive)
  have : C.Additive := inferInstanceAs
    ((constantSheaf (smallEtaleSiteTopology U) Ab.{1}).Additive)
  have hc : H.map (C.map u) ≫ b = b ≫ u := by
    obtain ⟨k, rfl⟩ := lam_end_zsmul ℓ ν u
    rw [C.map_zsmul, H.map_zsmul, C.map_id, H.map_id, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
  exact pairing_eval C H (etaleAug a (Lam.{0} ℓ ν)) b (T.tr a ν) (openTraceQ ℓ j d T)
    u (iotaQ ℓ ν) (openTraceQ_iota ℓ j d T ν) hc (openTraceLevels_aug ℓ j d ν T a)

set_option backward.isDefEq.respectTransparency.types false in

theorem openPairing_connected (ℓ : ℕ) [Fact ℓ.Prime] {U P V : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] [CompactSpace P] [QuasiSeparatedSpace P]
    (d ν : ℕ) (T : GeneratorTraces ℓ j d) (a : V ⟶ U) [Etale a] [ConnectedSpace V] :
    Function.Bijective (fun f : (shriek a).obj (const V (Lam.{0} ℓ ν)) ⟶ qSh ℓ U ↦
      (compactH j (2 * d)).map f ≫ openTraceQ ℓ j d T) := by
  let A := Lam.{0} ℓ ν
  let B := qAb ℓ
  let H := compactH j (2 * d)
  let τ := openTraceQ ℓ j d T
  let t := T.tr a ν
  let f := fun u : A ⟶ A ↦ u ≫ iotaQ ℓ ν
  let g := fun u : A ⟶ B ↦ etaleAug a A ≫ (Const U).map u
  have hf : Function.Bijective f := bijective_iotaQ_postcomp ℓ ν A (lam_nsmul_id ℓ ν)
  have hg : Function.Bijective g := connectedGeneratorHom_bijective a A B
  have : IsIso t := T.connected a ν
  let E := (asIso t).symm.homCongr (Iso.refl B)
  have hE (u : A ⟶ B) : E u = t ≫ u := by
    change t ≫ u ≫ 𝟙 B = t ≫ u
    rw [Category.comp_id]
  apply (Function.Bijective.of_comp_iff _ (hg.comp hf)).1
  change Function.Bijective (fun u : A ⟶ A ↦ H.map (g (f u)) ≫ τ)
  have he : (fun u : A ⟶ A ↦ H.map (g (f u)) ≫ τ) = E ∘ f :=
    funext fun u ↦ (openPairing_coeff ℓ j d ν T a u).trans (hE (f u)).symm
  rw [he]
  exact E.bijective.comp hf

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

open private WeilConjectures.PoincareDuality.TraceFK.generatorComponentOpen from Definitions.hex_89.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponents

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim
open scoped AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.TraceFK
open private generatorComponentOpen from Definitions.hex_89.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponents

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] [CompactSpace P]
  [QuasiSeparatedSpace P] (r : ℕ) (V : U.Etale) [IsLocallyNoetherian V.left]

theorem generatorComponent_connected (c : _root_.ConnectedComponents V.left) :
    ConnectedSpace (generatorComponent V c).left := by
  obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
  apply isConnected_iff_connectedSpace.mp
  change _root_.IsConnected (_root_.ConnectedComponents.mk ⁻¹' {_root_.ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

theorem pairing_bijective_of_cofan {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {I : Type*} {G : I → C} {F Q : C} {A : D} (ι : ∀ i, G i ⟶ F) (τ : H.obj Q ⟶ A)
    (hG : IsColimit (Cofan.mk F ι))
    (hH : IsColimit (Cofan.mk (H.obj F) fun i ↦ H.map (ι i)))
    (h : ∀ i, Function.Bijective (fun f : G i ⟶ Q ↦ H.map f ≫ τ)) :
    Function.Bijective (fun f : F ⟶ Q ↦ H.map f ≫ τ) := by
  refine ⟨fun f g hfg ↦ ?_, fun u ↦ ?_⟩
  · apply Cofan.IsColimit.hom_ext hG
    intro i
    apply (h i).1
    change H.map (ι i ≫ f) ≫ τ = H.map (ι i ≫ g) ≫ τ
    simp only [H.map_comp, Category.assoc, hfg]
  · choose f hf using fun i ↦ (h i).2 (H.map (ι i) ≫ u)
    let g := Cofan.IsColimit.desc hG f
    refine ⟨g, Cofan.IsColimit.hom_ext hH _ _ (fun i ↦ ?_)⟩
    change H.map (ι i) ≫ H.map g ≫ τ = H.map (ι i) ≫ u
    have hi : ι i ≫ g = f i := Cofan.IsColimit.fac hG f i
    rw [← H.map_comp_assoc, hi]
    exact hf i

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.PoincareDuality.TraceFK

theorem pairing_bijective_iso_source {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {F F' Q : C} {A : D} (e : F' ≅ F) (τ : H.obj Q ⟶ A)
    (h : Function.Bijective (fun f : F ⟶ Q ↦ H.map f ≫ τ)) :
    Function.Bijective (fun f : F' ⟶ Q ↦ H.map f ≫ τ) := by
  let E := e.symm.homCongr (Iso.refl Q)
  let K := (H.mapIso e).symm.homCongr (Iso.refl A)
  apply (Function.Bijective.of_comp_iff _ E.bijective).1
  have he : (fun f : F' ⟶ Q ↦ H.map f ≫ τ) ∘ E =
      K ∘ (fun f : F ⟶ Q ↦ H.map f ≫ τ) := by
    funext f
    change H.map (e.hom ≫ f ≫ 𝟙 Q) ≫ τ =
      H.map e.hom ≫ (H.map f ≫ τ) ≫ 𝟙 A
    simp only [Category.comp_id, H.map_comp, Category.assoc]
  rw [he]
  exact K.bijective.comp h

set_option backward.isDefEq.respectTransparency.types false in

theorem openPairing_native (ℓ : ℕ) [Fact ℓ.Prime] {U P V : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] [CompactSpace P] [QuasiSeparatedSpace P]
    (d ν : ℕ) (T : GeneratorTraces ℓ j d)
    (a : V ⟶ U) [Etale a] [IsLocallyNoetherian V] :
    Function.Bijective (fun f : (shriek a).obj (const V (Lam.{0} ℓ ν)) ⟶ qSh ℓ U ↦
      (compactH j (2 * d)).map f ≫ openTraceQ ℓ j d T) := by
  let V₀ := Scheme.Etale.mk a
  have : IsLocallyNoetherian V₀.left := inferInstanceAs (IsLocallyNoetherian V)
  let N := ℓ ^ (ν + 1)
  let H := compactH j (2 * d)
  let τ := openTraceQ ℓ j d T
  let inj := generatorComponentTransition a N
  have hc (c : _root_.ConnectedComponents V) :
      Function.Bijective (fun f : genSheaf (generatorComponent V₀ c) N ⟶ qSh ℓ U ↦ H.map f ≫ τ) := by
    let W := generatorComponent V₀ c
    have : Etale W.hom := W.prop
    have hW : ConnectedSpace W.left := generatorComponent_connected V₀ c
    exact @openPairing_connected ℓ _ U P W.left j _ _ _ d ν T W.hom W.prop hW
  exact pairing_bijective_of_cofan H inj τ (isColimit_nativeGenComponents a N)
    (isColimit_compactH_nativeComponents a j (2 * d) N) hc

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  {Xb : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g]
  {Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

include g in

theorem exists_trace_deg0 (hℓ : (ℓ : K) ≠ 0) (hproj : TraceFormula.Additivity.LocallyProjective K g)
    (d : ℕ) [SmoothOfRelativeDimension d (jCompl i ≫ g)] :
    ∃ Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
        →+ QlZl ℓ,
      ∀ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j] (ν : ℕ),
        DegZeroDuality ℓ i d Tr (shriekGen ℓ j ν) := by
  have : IsLocallyNoetherian Xb := LocallyOfFiniteType.isLocallyNoetherian (f := g)
  have : CompactSpace Xb := QuasiCompact.compactSpace_of_compactSpace g
  let T := TraceFK.generatorTraces ℓ hℓ (jCompl i) g hproj d
  let tr := TraceFK.openTraceQ ℓ (jCompl i) d T
  refine ⟨AddEquiv.ulift.toAddMonoidHom.comp tr.hom, ?_⟩
  intro V a _ ν
  let U := (openCompl i).toScheme
  let H := TraceFK.compactH (jCompl i) (2 * d)
  let G := shriekGen ℓ a ν
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (f := jCompl i)
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f := a)
  let e : G ≅ (shriek a).obj (const V (Lam.{0} ℓ ν)) :=
    ((shriekShAdj a).leftAdjointUniq (shriekAdj a)).app _ ≪≫
      (shriek a).mapIso ((restrIsoPullback a).app _ ≪≫ constIso a _)
  have hp : Function.Bijective (fun u : G ⟶ qSh ℓ U ↦ H.map u ≫ tr) :=
    TraceFK.pairing_bijective_iso_source H e tr
      (TraceFK.openPairing_native ℓ (jCompl i) d ν T a)
  let D : (H.obj G ⟶ qAb ℓ) ≃ (H.obj G →+ QlZl ℓ) :=
    { toFun := fun f ↦ AddEquiv.ulift.toAddMonoidHom.comp f.hom
      invFun := fun f ↦ AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp f)
      left_inv := fun f ↦ ConcreteCategory.hom_ext _ _ (fun x ↦ rfl)
      right_inv := fun f ↦ AddMonoidHom.ext (fun x ↦ rfl) }
  change Function.Bijective (fun y : Ext G (qSh ℓ U) 0 ↦
    (AddEquiv.ulift.toAddMonoidHom.comp tr.hom).comp
      ((cupHc ℓ i G (2 * d) 0 (2 * d) (add_zero _)).flip y))
  apply (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective G (qSh ℓ U))).1
  have he :
      ((fun y : Ext G (qSh ℓ U) 0 ↦
        (AddEquiv.ulift.toAddMonoidHom.comp tr.hom).comp
          ((cupHc ℓ i G (2 * d) 0 (2 * d) (add_zero _)).flip y)) ∘ Ext.mk₀) =
        D ∘ (fun u : G ⟶ qSh ℓ U ↦ H.map u ≫ tr) := by
    funext u
    apply AddMonoidHom.ext
    intro x
    change (tr (cupHc ℓ i G (2 * d) 0 (2 * d) (add_zero _) x (Ext.mk₀ u))).down =
      (tr (H.map u x)).down
    rw [TraceFK.cupHc_mk₀_eq_map]
    rfl
  rw [he]
  exact D.bijective.comp hp

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

theorem isConstructibleTorsion_shriekGen_of_isAffine {U V : Scheme.{0}} (j : V ⟶ U) [Etale j]
    [IsAffine V] [IsLocallyNoetherian U] (ν : ℕ) :
    IsConstructibleTorsion (shriekGen ℓ j ν) :=
  (isConstructibleTorsion_iso (shriekGenIso ℓ j ν)).2
    (isConstructibleTorsion_shriek_of_isAffine j (isFiniteLocallyConstant_constant V _))

theorem exists_epi_shriekGen_of_isNoetherian {U : Scheme.{0}} [IsNoetherian U]
    (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) :
    ∃ (V : Scheme.{0}) (j : V ⟶ U) (_ : Etale j) (ν : ℕ)
      (p : shriekGen ℓ j ν ⟶ F), IsAffine V ∧ IsConstructibleTorsion (shriekGen ℓ j ν) ∧ Epi p := by
  classical
  obtain ⟨S, -, hS⟩ := EmbedGlobal.exists_epi_genTot_small hF
  obtain ⟨ν, hn⟩ := hN
  let e : Fin S.card ≃ S := S.equivFin.symm
  let g : Fin S.card → Scheme.{0} := fun k ↦ (e k).1.V.left
  haveI : ∀ k, IsAffine (g k) := fun k ↦ (e k).1.affine
  let jY : ∐ g ⟶ U := Sigma.desc fun k ↦ (e k).1.V.hom
  haveI hjY : Etale jY := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun k ↦ (e k).1.V.prop
  let Y : U.Etale := MorphismProperty.Over.mk ⊤ jY hjY
  let σ : ∀ k, (e k).1.V ⟶ Y := fun k ↦
    MorphismProperty.Over.homMk (Sigma.ι g k) (Sigma.ι_desc _ _) trivial
  have hleft : ∀ {Z : U.Etale} (k : Fin S.card) (u : Z ⟶ (e k).1.V),
      (u ≫ σ k).left = u.left ≫ Sigma.ι g k := fun _ _ ↦ rfl

  have hglue := bijective_restrict_of_disjoint σ (isSheaf_forget F)
    (by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨⟨k, y⟩, rfl⟩ := (sigmaMk g).surjective x
      exact Set.mem_iUnion.2 ⟨k, y, (sigmaMk_mk g k y).symm⟩)
    (fun k ↦ ⟨fun {Z} u v huv ↦ MorphismProperty.Over.Hom.ext
      ((cancel_mono (Sigma.ι g k)).1
        ((hleft k u).symm.trans ((congrArg (fun φ ↦ φ.left) huv).trans (hleft k v))))⟩)
    (fun k l hkl Z u v huv ↦ isEmpty_of_commSq_sigmaι_of_ne (g := g) (a := u.left) (b := v.left)
      ⟨(hleft k u).symm.trans ((congrArg (fun φ ↦ φ.left) huv).trans (hleft l v))⟩ hkl)
  obtain ⟨s, hs⟩ := hglue.2 (fun k ↦ (e k).1.s)
  have hs' : ∀ k, F.obj.map (σ k).op s = (e k).1.s := fun k ↦ congr_fun hs k
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hkill : (ℓ ^ (ν + 1)) • 𝟙 F = 0 := by
    rw [pow_succ, mul_nsmul, hn, smul_zero]
  have hs0 : (ℓ ^ (ν + 1)) • s = 0 := by
    have h := nsmul_hom_apply (𝟙 F) (ℓ ^ (ν + 1)) (op Y) s
    rw [hkill, zero_hom_apply, id_app_apply] at h
    exact h.symm
  have hepi : Epi (gen (V := Y) (N := ℓ ^ (ν + 1)) s hs0) := by
    constructor
    intro Z u v huv
    have h1 : u.hom.app (op Y) s = v.hom.app (op Y) s := by
      have h := (gen_comp u s hs0).symm.trans (huv.trans (gen_comp v s hs0))
      have h' := congrArg (fun φ ↦ φ.hom.app (op Y) (eSec Y (ℓ ^ (ν + 1)))) h
      simpa only [gen_app_eSec] using h'
    have h2 : ∀ k, u.hom.app (op (e k).1.V) (e k).1.s = v.hom.app (op (e k).1.V) (e k).1.s := by
      intro k
      rw [← hs' k, NatTrans.naturality_apply u.hom, NatTrans.naturality_apply v.hom, h1]
    apply (cancel_epi (genTot S)).1
    refine biproduct.hom_ext' _ _ fun a ↦ ?_
    obtain ⟨k, rfl⟩ := e.surjective a
    simp only [genTot, biproduct.ι_desc_assoc, gen_comp, h2 k]
  refine ⟨∐ g, jY, hjY, ν, (shriekGenIso ℓ jY ν).hom ≫ gen (V := Y) (N := ℓ ^ (ν + 1)) s hs0,
    inferInstance, isConstructibleTorsion_shriekGen_of_isAffine ℓ jY ν, ?_⟩
  exact @epi_comp _ _ _ _ _ _ inferInstance _ hepi

section Map

variable {U V W : Scheme.{0}} (j : V ⟶ U) [Etale j] (h : W ⟶ V) [Etale h] (ν : ℕ)

theorem epi_shriekGenMap (hsurj : Function.Surjective h) : Epi (shriekGenMap ℓ j h ν) := by
  have hcov : Sieve.ofArrows (fun _ : PUnit.{1} ↦ shriekGenObj (h ≫ j))
      (fun _ ↦ shriekGenObjHom j h) ∈ Scheme.smallEtaleTopology U (shriekGenObj j) :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff _).2
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨PUnit.unit, hsurj x⟩)
  have hepi : Epi (gen (V := shriekGenObj (h ≫ j)) (N := ℓ ^ (ν + 1)) (shriekGenSec ℓ j h ν)
      (nsmul_shriekGenSec ℓ j h ν)) := by
    constructor
    intro Z u v huv
    have h1 : u.hom.app _ (shriekGenSec ℓ j h ν) = v.hom.app _ (shriekGenSec ℓ j h ν) := by
      have e := (gen_comp u _ (nsmul_shriekGenSec ℓ j h ν)).symm.trans
        (huv.trans (gen_comp v _ (nsmul_shriekGenSec ℓ j h ν)))
      have e' := congrArg
        (fun φ ↦ φ.hom.app (op (shriekGenObj (h ≫ j))) (eSec (shriekGenObj (h ≫ j)) (ℓ ^ (ν + 1)))) e
      simpa only [gen_app_eSec] using e'
    apply hom_ext_eSec
    refine eq_of_locally Z _ hcov _ _ ?_
    rintro T _ ⟨_, f, _, ⟨_⟩, rfl⟩
    rw [op_comp, Z.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ← NatTrans.naturality_apply u.hom, ← NatTrans.naturality_apply v.hom]
    exact congrArg _ h1
  unfold shriekGenMap
  exact @epi_comp _ _ _ _ _ _ inferInstance _ (@epi_comp _ _ _ _ _ _ hepi _ inferInstance)

end Map

section Disj

attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

variable {U : Scheme.{0}} (N : ℕ)

theorem isIso_genHomOf_desc {T : U.Etale} {n : ℕ} {Tk : Fin n → U.Etale} (m : ∀ k, Tk k ⟶ T)
    (hcov : ⋃ k, Set.range (m k).left = Set.univ) (hmono : ∀ k, Mono (m k))
    (hdisj : ∀ k l, k ≠ l → ∀ (Y : U.Etale) (a : Y ⟶ Tk k) (b : Y ⟶ Tk l),
      a ≫ m k = b ≫ m l → IsEmpty Y.left) :
    IsIso (biproduct.desc fun k ↦ genHomOf N (m k)) := by
  classical
  have hD := bijective_restrict_of_disjoint m
    (isSheaf_forget (⨁ fun k ↦ genSheaf (Tk k) N)) hcov hmono hdisj
  have hT := bijective_restrict_of_disjoint m (isSheaf_forget (genSheaf T N)) hcov hmono hdisj
  obtain ⟨σ, hσ⟩ := hD.2
    (fun k ↦ (biproduct.ι (fun k ↦ genSheaf (Tk k) N) k).hom.app _ (eSec (Tk k) N))
  have hσ' : ∀ k, (⨁ fun k ↦ genSheaf (Tk k) N).obj.map (m k).op σ =
      (biproduct.ι (fun k ↦ genSheaf (Tk k) N) k).hom.app _ (eSec (Tk k) N) :=
    fun k ↦ congr_fun hσ k
  have hNσ : N • σ = 0 := by
    apply hD.1
    funext k
    refine (map_nsmul (ConcreteCategory.hom
      ((⨁ fun k ↦ genSheaf (Tk k) N).obj.map (m k).op)) N σ).trans ?_
    refine Eq.trans ?_ (map_zero (ConcreteCategory.hom
      ((⨁ fun k ↦ genSheaf (Tk k) N).obj.map (m k).op))).symm
    rw [hσ' k, ← map_nsmul, nsmul_eSec, map_zero]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : genSheaf T N ⟶ ⨁ fun k ↦ genSheaf (Tk k) N,
      ψ.hom.app (op T) (eSec T N) = σ := ⟨gen σ hNσ, gen_app_eSec σ hNσ⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (⨁ fun k ↦ genSheaf (Tk k) N) ⟶ genSheaf T N,
      φ = biproduct.desc fun k ↦ genHomOf N (m k) := ⟨_, rfl⟩
  have hιφ : ∀ k, biproduct.ι (fun k ↦ genSheaf (Tk k) N) k ≫ φ = genHomOf N (m k) := by
    intro k
    rw [hφ, biproduct.ι_desc]
  have hφσ : φ.hom.app (op T) σ = eSec T N := by
    apply hT.1
    funext k
    show (genSheaf T N).obj.map (m k).op (φ.hom.app (op T) σ) =
      (genSheaf T N).obj.map (m k).op (eSec T N)
    rw [← NatTrans.naturality_apply φ.hom, hσ' k]
    change (biproduct.ι (fun k ↦ genSheaf (Tk k) N) k ≫ φ).hom.app _ (eSec (Tk k) N) = _
    rw [hιφ, genHomOf_app_eSec]
  rw [← hφ]
  refine ⟨ψ, ?_, ?_⟩
  · refine biproduct.hom_ext' _ _ fun k ↦ ?_
    rw [← Category.assoc, hιφ, Category.comp_id]
    apply hom_ext_eSec
    change ψ.hom.app (op (Tk k)) ((genHomOf N (m k)).hom.app (op (Tk k)) (eSec (Tk k) N)) = _
    rw [genHomOf_app_eSec, NatTrans.naturality_apply ψ.hom, hψ, hσ' k]
  · apply hom_ext_eSec
    rw [id_app_apply]
    change φ.hom.app (op T) (ψ.hom.app (op T) (eSec T N)) = eSec T N
    rw [hψ, hφσ]

lemma mk₀_comp_eq_zero_of_biproduct {n : ℕ} {f : Fin n → SmallEtaleAbelianSheaf U}
    {Z G : SmallEtaleAbelianSheaf U} (g : (⨁ f) ⟶ Z) {s : ℕ} (x : Ext Z G s)
    (h : ∀ k, (Ext.mk₀ (biproduct.ι f k ≫ g)).comp x (zero_add s) = 0) :
    (Ext.mk₀ g).comp x (zero_add s) = 0 := by
  classical
  let Φ : ((⨁ f) ⟶ Z) →+ Ext (⨁ f) G s :=
    AddMonoidHom.mk' (fun g ↦ (Ext.mk₀ g).comp x (zero_add s))
      (fun a b ↦ by rw [Ext.mk₀_add, Ext.add_comp])
  have e : g = ∑ k, biproduct.π f k ≫ (biproduct.ι f k ≫ g) := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp]
  have h2 : Φ g = 0 := by
    rw [e, map_sum]
    refine Finset.sum_eq_zero fun k _hk ↦ ?_
    show (Ext.mk₀ (biproduct.π f k ≫ (biproduct.ι f k ≫ g))).comp x (zero_add s) = 0
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h k, Ext.comp_zero]
  exact h2

end Disj

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma sigmaObjHom_left {Z : U.Etale} (k : Fin n) (u : Z ⟶ shriekGenObj (hk k ≫ j)) :
    (u ≫ sigmaObjHom j Wk hk k).left = u.left ≫ Sigma.ι Wk k := rfl

lemma isIso_sigma_genHomOf (N : ℕ) :
    IsIso (biproduct.desc fun k ↦ genHomOf N (sigmaObjHom j Wk hk k)) :=
  isIso_genHomOf_desc N _
    (by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨⟨k, y⟩, rfl⟩ := (sigmaMk Wk).surjective x
      exact Set.mem_iUnion.2 ⟨k, y, (sigmaMk_mk Wk k y).symm⟩)
    (fun k ↦ ⟨fun {Z} u v huv ↦ MorphismProperty.Over.Hom.ext
      ((cancel_mono (Sigma.ι Wk k)).1
        ((sigmaObjHom_left j Wk hk k u).symm.trans
          ((congrArg (fun φ ↦ φ.left) huv).trans (sigmaObjHom_left j Wk hk k v))))⟩)
    (fun k l hkl Z u v huv ↦ isEmpty_of_commSq_sigmaι_of_ne (g := Wk) (a := u.left)
      (b := v.left) ⟨(sigmaObjHom_left j Wk hk k u).symm.trans
        ((congrArg (fun φ ↦ φ.left) huv).trans (sigmaObjHom_left j Wk hk l v))⟩ hkl)

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

lemma mk₀_shriekGenMap_comp_eq_zero_iff (W : Scheme.{0}) (h : W ⟶ V) [Etale h] {s : ℕ}
    (y : Ext (shriekGen ℓ j ν) (qSh ℓ U) s) :
    (Ext.mk₀ (shriekGenMap ℓ j h ν)).comp y (zero_add s) = 0 ↔
      (Ext.mk₀ (genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h))).comp
        ((Ext.mk₀ (shriekGenIso ℓ j ν).inv).comp y (zero_add s)) (zero_add s) = 0 := by
  rw [shriekGenMap_eq, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
  exact (extPrecompIso (shriekGenIso ℓ (h ≫ j) ν) _ s).map_eq_zero_iff

theorem mk₀_shriekGenMap_sigma_comp_eq_zero {s : ℕ} (y : Ext (shriekGen ℓ j ν) (qSh ℓ U) s)
    (hy : ∀ k, (Ext.mk₀ (shriekGenMap ℓ j (hk k) ν)).comp y (zero_add s) = 0) :
    (Ext.mk₀ (shriekGenMap ℓ j (Sigma.desc hk) ν)).comp y (zero_add s) = 0 := by
  classical
  rw [mk₀_shriekGenMap_comp_eq_zero_iff]
  set x := (Ext.mk₀ (shriekGenIso ℓ j ν).inv).comp y (zero_add s)
  have hmk : ∀ k, sigmaObjHom j Wk hk k ≫ shriekGenObjHom j (Sigma.desc hk) =
      shriekGenObjHom j (hk k) := fun k ↦ MorphismProperty.Over.Hom.ext (Sigma.ι_desc _ _)
  haveI := isIso_sigma_genHomOf j Wk hk (ℓ ^ (ν + 1))
  set φ := biproduct.desc fun k ↦ genHomOf (ℓ ^ (ν + 1)) (sigmaObjHom j Wk hk k)
  have h1 : (Ext.mk₀ (φ ≫ genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)))).comp x
      (zero_add s) = 0 := by
    refine mk₀_comp_eq_zero_of_biproduct (Z := genSheaf (shriekGenObj j) (ℓ ^ (ν + 1))) _ x
      fun k ↦ ?_
    rw [← Category.assoc, biproduct.ι_desc, genHomOf_comp, hmk]
    exact (mk₀_shriekGenMap_comp_eq_zero_iff ℓ j ν _ (hk k) y).1 (hy k)
  have e : genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)) =
      inv φ ≫ φ ≫ genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)) := by
    rw [IsIso.inv_hom_id_assoc]
  rw [e, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h1, Ext.comp_zero]

theorem isConstructibleTorsion_shriekGen_sigma
    (hc : ∀ k, IsConstructibleTorsion (shriekGen ℓ (hk k ≫ j) ν)) :
    IsConstructibleTorsion (shriekGen ℓ (Sigma.desc hk ≫ j) ν) := by
  haveI := isIso_sigma_genHomOf j Wk hk (ℓ ^ (ν + 1))
  refine (isConstructibleTorsion_iso ((shriekGenIso ℓ (Sigma.desc hk ≫ j) ν) ≪≫
    (asIso (biproduct.desc fun k ↦ genHomOf (ℓ ^ (ν + 1)) (sigmaObjHom j Wk hk k))).symm)).2 ?_
  exact isConstructibleTorsion_biproduct _ fun k ↦
    (isConstructibleTorsion_iso (shriekGenIso ℓ (hk k ≫ j) ν)).1 (hc k)

omit [∀ k, Etale (hk k)] in
lemma surjective_sigmaDesc (hcov : ⋃ k, Set.range (hk k) = Set.univ) :
    Function.Surjective (Sigma.desc hk) := by
  intro v
  obtain ⟨k, w, rfl⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ v :
    v ∈ ⋃ k, Set.range (hk k))
  exact ⟨Sigma.ι Wk k w, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Hc

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

lemma hcMap_comp {F G H : SmallEtaleAbelianSheaf (openCompl i).toScheme} (f : F ⟶ G) (g : G ⟶ H)
    (r : ℕ) : hcMap i (f ≫ g) r = (hcMap i g r).comp (hcMap i f r) := by
  ext x
  show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (f ≫ g))) (add_zero r) =
    (x.comp (Ext.mk₀ ((shriek (jCompl i)).map f)) (add_zero r)).comp
      (Ext.mk₀ ((shriek (jCompl i)).map g)) (add_zero r)
  rw [CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]

end Hc

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

end Dual

theorem exists_cover_ext_shriekGen_eq_zero {U V : Scheme.{0}} (j : V ⟶ U) [Etale j]
    [CompactSpace V] [IsLocallyNoetherian U] (ν : ℕ)
    (hG : IsConstructibleTorsion (shriekGen ℓ j ν)) (s : ℕ) (hs : 0 < s)
    (y : Ext (shriekGen ℓ j ν) (qSh ℓ U) s) :
    ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : Etale h), Function.Surjective h ∧
      IsConstructibleTorsion (shriekGen ℓ (h ≫ j) ν) ∧
        (Ext.mk₀ (shriekGenMap ℓ j h ν)).comp y (zero_add s) = 0 := by
  obtain ⟨n, Wk, hk, hke, hcov, hc, hy⟩ :=
    exists_finite_cover_ext_shriekGen_eq_zero ℓ j ν hG s hs y
  exact ⟨∐ Wk, Sigma.desc hk, inferInstance, surjective_sigmaDesc Wk hk hcov,
    isConstructibleTorsion_shriekGen_sigma ℓ j ν Wk hk hc,
    mk₀_shriekGenMap_sigma_comp_eq_zero ℓ j ν Wk hk y hy⟩

theorem ext_effaceable_shriekGen {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {V : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme) [Etale j]
    [CompactSpace V] [IsLocallyNoetherian (openCompl i).toScheme] (ν : ℕ)
    (hG : IsConstructibleTorsion (shriekGen ℓ j ν)) (s : ℕ) (hs : 0 < s)
    (y : Ext (shriekGen ℓ j ν) (qSh ℓ (openCompl i).toScheme) s) :
    ∃ (W : Scheme.{0}) (j' : W ⟶ (openCompl i).toScheme) (_ : Etale j') (ν' : ℕ)
      (q : shriekGen ℓ j' ν' ⟶ shriekGen ℓ j ν), IsConstructibleTorsion (shriekGen ℓ j' ν') ∧
        Epi q ∧ (Ext.mk₀ q).comp y (zero_add s) = 0 := by

  obtain ⟨W, h, hh, hsurj, hW, hy⟩ := exists_cover_ext_shriekGen_eq_zero ℓ j ν hG s hs y
  exact ⟨W, h ≫ j, inferInstance, ν, shriekGenMap ℓ j h ν, hW, epi_shriekGenMap ℓ j h ν hsurj, hy⟩

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Steps

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

theorem exists_epi_shriekGen [AlgebraicGeometry.IsNoetherian (openCompl i).toScheme]
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme)
    (hF : IsConstructibleTorsion F) (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) :
    ∃ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) (_ : Etale j) (ν : ℕ)
      (p : shriekGen ℓ j ν ⟶ F), IsConstructibleTorsion (shriekGen ℓ j ν) ∧ Epi p := by

  obtain ⟨V, j, hj, ν, p, -, hc, hp⟩ := exists_epi_shriekGen_of_isNoetherian ℓ F hF hN
  exact ⟨V, j, hj, ν, p, hc, hp⟩

theorem ext_effaceable [AlgebraicGeometry.IsNoetherian (openCompl i).toScheme]
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme)
    (hF : IsConstructibleTorsion F) (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0)
    (s : ℕ) (hs : 0 < s) (y : Ext F (qSh ℓ (openCompl i).toScheme) s) :
    ∃ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) (_ : Etale j) (ν : ℕ)
      (p : shriekGen ℓ j ν ⟶ F), IsConstructibleTorsion (shriekGen ℓ j ν) ∧
        Epi p ∧ (Ext.mk₀ p).comp y (zero_add s) = 0 := by

  obtain ⟨V, j, hj, ν, p₀, hV, hG, hp₀⟩ := exists_epi_shriekGen_of_isNoetherian ℓ F hF hN
  have := hj
  obtain ⟨W, j', hj', ν', q, hW, hq, hqy⟩ :=
    ext_effaceable_shriekGen ℓ i j ν hG s hs ((Ext.mk₀ p₀).comp y (zero_add s))
  refine ⟨W, j', hj', ν', q ≫ p₀, hW, by have := hq; have := hp₀; infer_instance, ?_⟩
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hqy]

attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

variable {K : Type} [Field K] [IsAlgClosed K] (g : Xb ⟶ Spec (.of K)) [IsProper g]

include g in

theorem hc_vanishing (hℓ : (ℓ : K) ≠ 0) (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ)
    [SmoothOfRelativeDimension d (jCompl i ≫ g)]
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r) :=

  RfShriek.hc_vanishing_field (jCompl i) g hproj d
    (TraceFormula.NoetherProj.topologicalKrullDim_le_of_smooth (jCompl i ≫ g) d) ℓ hℓ F hF hN r hr

end Steps

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

theorem shriekGenMap_comp_eq :
    shriekGenMap ℓ j (h₂ ≫ h₁) ν =
      reassocMap ℓ j h₁ h₂ ν ≫ shriekGenMap ℓ (h₁ ≫ j) h₂ ν ≫ shriekGenMap ℓ j h₁ ν := by
  have key : genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom (h₁ ≫ j) h₂) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h₁) =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (h₂ ≫ h₁)) := by
    rw [genHomOf_comp, genHomOf_comp]
    congr 1
  rw [reassocMap, shriekGenMap_eq, shriekGenMap_eq, shriekGenMap_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

end Functoriality

theorem hcMap_shriekGenMap_comp {V V₀ W : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme)
    [AlgebraicGeometry.Etale j] (h₀ : V₀ ⟶ V) [AlgebraicGeometry.Etale h₀] (h : W ⟶ V₀)
    [AlgebraicGeometry.Etale h] (ν r : ℕ) (H : hcMap i (shriekGenMap ℓ (h₀ ≫ j) h ν) r = 0) :
    hcMap i (shriekGenMap ℓ j (h ≫ h₀) ν) r = 0 := by
  rw [shriekGenMap_comp_eq, hcMap_comp, hcMap_comp, H, AddMonoidHom.comp_zero,
    AddMonoidHom.zero_comp]

end FundCurve

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem hcW_eq_zero_of_model {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {V : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme) [Etale j] (ν : ℕ)
    {W : Scheme.{0}} (h : W ⟶ V) [IsOpenImmersion h] {B : Type} [CommRing B] (D : ElemFibData B)
    (e : W ⟶ D.X) [IsOpenImmersion e]
    {Sb Zs : Scheme.{0}} (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] (N : ℕ)
    (E : SmallEtaleAbelianSheaf W ⥤ DerivedCategory (SmallEtaleAbelianSheaf Sb))
    (hcomp : ∀ {W' : Scheme.{0}} (m : W' ⟶ W) [Etale m] (ν r : ℕ),
        (hcLerayH Sb r).map (E.map (shriekGenMap ℓ (𝟙 W) m ν)) = 0 →
          hcMap i (shriekGenMap ℓ (h ≫ j) m ν) r = 0)
    (hgr₂ : ∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
        (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
          (∀ p, p + 2 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 2).map ψ)) p = 0) →
            (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncGT 1).map
              ((DerivedCategory.TStructure.t.truncGT 0).map (E.map ψ))) = 0)
    (hgr₁ : ∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
        (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
          (∀ p, p + 1 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 1).map ψ)) p = 0) →
            (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncLE 1).map
              ((DerivedCategory.TStructure.t.truncGT 0).map (E.map ψ))) = 0)
    (hgr₀ : ∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
        (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
          (∀ p, p + 0 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 0).map ψ)) p = 0) →
            (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncLE 0).map (E.map ψ)) = 0)
    {W₁ W₂ W₃ : Scheme.{0}} (j₁ : W₁ ⟶ W) (j₂ : W₂ ⟶ W₁) (j₃ : W₃ ⟶ W₂) [Etale j₁] [Etale j₂]
    [Etale j₃]
    (h₁ : ∀ q p, p + q ≠ N → hcMap iS ((shriek eS).map
      ((RfShriek.higher e D.f q).map (shriekGenMap ℓ (𝟙 W) j₁ ν))) p = 0)
    (h₂ : ∀ q p, p + q ≠ N → hcMap iS ((shriek eS).map
      ((RfShriek.higher e D.f q).map (shriekGenMap ℓ (j₁ ≫ 𝟙 W) j₂ ν))) p = 0)
    (h₃ : ∀ q p, p + q ≠ N → hcMap iS ((shriek eS).map
      ((RfShriek.higher e D.f q).map (shriekGenMap ℓ (j₂ ≫ j₁ ≫ 𝟙 W) j₃ ν))) p = 0) :
    ∀ r, r ≠ N → hcMap i (shriekGenMap ℓ (h ≫ j) (j₃ ≫ j₂ ≫ j₁) ν) r = 0 := by
  intro r hr

  have g₃ := hgr₂ (shriekGenMap ℓ (j₂ ≫ j₁ ≫ 𝟙 W) j₃ ν) ⟨ν + 1, shriekGen_torsion ℓ _ ν⟩ ⟨ν + 1, shriekGen_torsion ℓ _ ν⟩ r
    (fun p hp ↦ h₃ 2 p (by omega))
  have g₂ := hgr₁ (shriekGenMap ℓ (j₁ ≫ 𝟙 W) j₂ ν) ⟨ν + 1, shriekGen_torsion ℓ _ ν⟩ ⟨ν + 1, shriekGen_torsion ℓ _ ν⟩ r
    (fun p hp ↦ h₂ 1 p (by omega))
  have g₁ := hgr₀ (shriekGenMap ℓ (𝟙 W) j₁ ν) ⟨ν + 1, shriekGen_torsion ℓ _ ν⟩ ⟨ν + 1, shriekGen_torsion ℓ _ ν⟩ r
    (fun p hp ↦ h₁ 0 p (by omega))

  have hW : ∀ (m : W₃ ⟶ W) [Etale m], m = (j₃ ≫ j₂) ≫ j₁ →
      (hcLerayH Sb r).map (E.map (shriekGenMap ℓ (𝟙 W) m ν)) = 0 := by
    intro m _ hm
    subst hm
    rw [shriekGenMap_comp_eq ℓ (𝟙 W) j₁ (j₃ ≫ j₂) ν,
      shriekGenMap_comp_eq ℓ (j₁ ≫ 𝟙 W) j₂ j₃ ν]
    let t := DerivedCategory.TStructure.t (C := SmallEtaleAbelianSheaf Sb)
    have h₀ : (hcLerayH Sb r).map ((t.truncGT (0 + 1)).map ((t.truncGT 0).map
        (E.map (reassocMap ℓ (𝟙 W) j₁ (j₃ ≫ j₂) ν) ≫ E.map (reassocMap ℓ (j₁ ≫ 𝟙 W) j₂ j₃ ν) ≫
          E.map (shriekGenMap ℓ (j₂ ≫ j₁ ≫ 𝟙 W) j₃ ν)))) = 0 := by
      have g₃' : (hcLerayH Sb r).map ((t.truncGT (0 + 1)).map ((t.truncGT 0).map
          (E.map (shriekGenMap ℓ (j₂ ≫ j₁ ≫ 𝟙 W) j₃ ν)))) = 0 := g₃
      simp only [Functor.map_comp]
      rw [g₃', Limits.comp_zero, Limits.comp_zero]
    have key := map_comp₃_eq_zero_of_trunc t (hcLerayH Sb r) 0 _
      (E.map (shriekGenMap ℓ (j₁ ≫ 𝟙 W) j₂ ν)) (E.map (shriekGenMap ℓ (𝟙 W) j₁ ν)) h₀ g₂ g₁
    simpa only [Functor.map_comp, Category.assoc] using key
  have hW' := hW (j₃ ≫ j₂ ≫ j₁) (Category.assoc _ _ _).symm

  exact hcomp (j₃ ≫ j₂ ≫ j₁) ν r hW'

end WeilConjectures.PoincareDuality.FundSucc
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Rel

variable {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
  [IsOpenImmersion e]

end Rel

theorem exists_baseCompactification {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (d : ℕ) (q : Spec (.of B) ⟶ Spec (.of K))
    [SmoothOfRelativeDimension d q] :
    ∃ (Sb Zs : Scheme.{0}) (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) (_ : IsClosedImmersion iS)
      (_ : IsProper gS) (_ : TraceFormula.Additivity.LocallyProjective K gS)
      (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) (_ : IsIso eS),
      SmoothOfRelativeDimension d (jCompl iS ≫ gS) ∧ eS ≫ jCompl iS ≫ gS = q := by
  exact WeilConjectures.PoincareDuality.FundSucc.exists_baseCompactification_prime d q

section E6

variable {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
  [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] {B' : Type} [CommRing B']
  (φ : B →+* B')

variable [Etale (Spec.map (CommRingCat.ofHom φ))]

end E6

theorem hcW_eq_zero_of_threeSteps (d : ℕ) {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) (i : Zc ⟶ Xb)
    [IsClosedImmersion i] [IsProper g] (hproj : TraceFormula.Additivity.LocallyProjective K g)
    [SmoothOfRelativeDimension (d + 1) (jCompl i ≫ g)]
    (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j] (ν : ℕ)
    (W : Scheme.{0}) (h : W ⟶ V) [IsOpenImmersion h] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) (e : W ⟶ D.X) [IsOpenImmersion e]
    (q : Spec (.of B) ⟶ Spec (.of K)) [IsAffine W]
    (hfac : e ≫ D.f ≫ q = h ≫ j ≫ jCompl i ≫ g)
    {Sb Zs : Scheme.{0}} (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    [IsProper gS] (hprojS : TraceFormula.Additivity.LocallyProjective K gS)
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] (heS : eS ≫ jCompl iS ≫ gS = q)
    {W₁ W₂ W₃ : Scheme.{0}} (j₁ : W₁ ⟶ W) (j₂ : W₂ ⟶ W₁) (j₃ : W₃ ⟶ W₂) [Etale j₁] [Etale j₂]
    [Etale j₃]
    (h₁ : ∀ q p, p + q ≠ 2 * (d + 1) → hcRel D e iS eS (shriekGenMap ℓ (𝟙 W) j₁ ν) q p = 0)
    (h₂ : ∀ q p, p + q ≠ 2 * (d + 1) →
      hcRel D e iS eS (shriekGenMap ℓ (j₁ ≫ 𝟙 W) j₂ ν) q p = 0)
    (h₃ : ∀ q p, p + q ≠ 2 * (d + 1) →
      hcRel D e iS eS (shriekGenMap ℓ (j₂ ≫ j₁ ≫ 𝟙 W) j₃ ν) q p = 0) :
    ∀ r, r ≠ 2 * (d + 1) → hcMap i (shriekGenMap ℓ (h ≫ j) (j₃ ≫ j₂ ≫ j₁) ν) r = 0 := by
  obtain ⟨E, hcomp, hgr₂, hgr₁, hgr₀⟩ := WeilConjectures.Etale.HL.hcLerayModel_gen ℓ d hℓ g i hproj V j W h B D e q hfac
    gS iS hprojS eS heS
  exact hcW_eq_zero_of_model ℓ i j ν h D e iS eS (2 * (d + 1)) E hcomp hgr₂ hgr₁ hgr₀ j₁ j₂ j₃
    h₁ h₂ h₃

theorem hc_eq_zero_of_threeSteps (d : ℕ) {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) (i : Zc ⟶ Xb)
    [IsClosedImmersion i] [IsProper g] (hproj : TraceFormula.Additivity.LocallyProjective K g)
    [SmoothOfRelativeDimension (d + 1) (jCompl i ≫ g)]
    (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j] (ν : ℕ)
    (W : Scheme.{0}) (h : W ⟶ V) [IsOpenImmersion h] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) (e : W ⟶ D.X) [IsOpenImmersion e]
    (q : Spec (.of B) ⟶ Spec (.of K)) [IsAffine W]
    (hfac : e ≫ D.f ≫ q = h ≫ j ≫ jCompl i ≫ g)
    {Sb Zs : Scheme.{0}} (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    [IsProper gS] (hprojS : TraceFormula.Additivity.LocallyProjective K gS)
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] (heS : eS ≫ jCompl iS ≫ gS = q)
    {W₁ W₂ W₃ : Scheme.{0}} (j₁ : W₁ ⟶ W) (j₂ : W₂ ⟶ W₁) (j₃ : W₃ ⟶ W₂) [Etale j₁] [Etale j₂]
    [Etale j₃]
    (h₁ : ∀ q p, p + q ≠ 2 * (d + 1) → hcRel D e iS eS (shriekGenMap ℓ (𝟙 W) j₁ ν) q p = 0)
    (h₂ : ∀ q p, p + q ≠ 2 * (d + 1) →
      hcRel D e iS eS (shriekGenMap ℓ (j₁ ≫ 𝟙 W) j₂ ν) q p = 0)
    (h₃ : ∀ q p, p + q ≠ 2 * (d + 1) →
      hcRel D e iS eS (shriekGenMap ℓ (j₂ ≫ j₁ ≫ 𝟙 W) j₃ ν) q p = 0) :
    ∀ r, r ≠ 2 * (d + 1) → hcMap i (shriekGenMap ℓ j (j₃ ≫ j₂ ≫ j₁ ≫ h) ν) r = 0 := by
  intro r hr
  have hW := hcW_eq_zero_of_threeSteps ℓ d hℓ g i hproj V j ν W h B D e q hfac gS iS hprojS eS
    heS j₁ j₂ j₃ h₁ h₂ h₃ r hr
  have key : ∀ (m : W₃ ⟶ V) [Etale m], m = (j₃ ≫ j₂ ≫ j₁) ≫ h →
      hcMap i (shriekGenMap ℓ j m ν) r = 0 := by
    intro m _ hm
    subst hm
    exact hcMap_shriekGenMap_comp ℓ i j h (j₃ ≫ j₂ ≫ j₁) ν r hW
  exact key _ (by simp only [Category.assoc])

theorem lerayStep (d : ℕ) (hd : FundamentalLemma ℓ d) {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) (i : Zc ⟶ Xb)
    [IsClosedImmersion i] [IsProper g] (hproj : TraceFormula.Additivity.LocallyProjective K g)
    [SmoothOfRelativeDimension (d + 1) (jCompl i ≫ g)]
    (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j] (ν : ℕ) (v : V)
    (W : Scheme.{0}) (h : W ⟶ V) [IsOpenImmersion h] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) (e : W ⟶ D.X) [IsOpenImmersion e]
    (q : Spec (.of B) ⟶ Spec (.of K)) [IsAffine W] [SmoothOfRelativeDimension d q]
    (hfac : e ≫ D.f ≫ q = h ≫ j ≫ jCompl i ≫ g) (w : W) (hw : h w = v)
    (hwc : IsClosed ({w} : Set W))
    (hrel : ∀ (W₀ : Scheme.{0}) (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀] (w₀ : W₀),
      IsClosed ({w₀} : Set W₀) → ∀ ν, RelStepConclusion ℓ D e j₀ ν w₀) :
    ∃ (W' : Scheme.{0}) (h' : W' ⟶ V) (_ : Etale h'), IsAffine W' ∧ v ∈ Set.range h' ∧
      ∀ r, r ≠ 2 * (d + 1) → hcMap i (shriekGenMap ℓ j h' ν) r = 0 := by
  obtain ⟨Sb, Zs, gS, iS, _, _, hprojS, eS, _, hS, heS⟩ := exists_baseCompactification d q
  have := hS
  obtain ⟨W₁, j₁, _, w₁, _, hw₁c, hw₁, H₁⟩ :=
    oneStep ℓ d hd hℓ gS iS hprojS eS D e hrel ν (𝟙 W) w hwc
  obtain ⟨W₂, j₂, _, w₂, _, hw₂c, hw₂, H₂⟩ :=
    oneStep ℓ d hd hℓ gS iS hprojS eS D e hrel ν (j₁ ≫ 𝟙 W) w₁ hw₁c
  obtain ⟨W₃, j₃, _, w₃, _, -, hw₃, H₃⟩ :=
    oneStep ℓ d hd hℓ gS iS hprojS eS D e hrel ν (j₂ ≫ j₁ ≫ 𝟙 W) w₂ hw₂c
  refine ⟨W₃, j₃ ≫ j₂ ≫ j₁ ≫ h, inferInstance, inferInstance, ⟨w₃, ?_⟩,
    hc_eq_zero_of_threeSteps ℓ d hℓ g i hproj V j ν W h B D e q hfac gS iS hprojS eS heS
      j₁ j₂ j₃ H₁ H₂ H₃⟩
  simp only [Scheme.Hom.comp_apply, hw₃, hw₂, hw₁, hw]

end WeilConjectures.PoincareDuality.FundSucc
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Curve WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Rel

variable {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
  [IsOpenImmersion e]

theorem relStep {K : Type} [Field K] [IsAlgClosed K] [Algebra K B] [Algebra.FiniteType K B]
    (hℓ : (ℓ : K) ≠ 0) [IsAffine W] (u : W ⟶ Spec (.of (Polynomial B))) [Etale u]
    (hu : e ≫ D.f = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))
    (hπ : e ≫ D.π = u ≫ P1.ιU B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (ν : ℕ) (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) : RelStepConclusion ℓ D e j₀ ν w₀ :=
  WeilConjectures.Etale.relStep_of_chart ℓ D e hℓ u hu hπ j₀ ν w₀ hw₀

end Rel

theorem fundamental_lemma_succ' (d : ℕ) (hd : FundamentalLemma ℓ d) :
    FundamentalLemma ℓ (d + 1) := by
  intro K _ _ hℓ Xb Zc g i _ _ hproj _ V j _ ν v hv
  have hV : SmoothOfRelativeDimension (0 + (d + 1)) (j ≫ jCompl i ≫ g) := inferInstance
  rw [Nat.zero_add] at hV
  have : Smooth (j ≫ jCompl i ≫ g) := SmoothOfRelativeDimension.smooth (d + 1) _
  have : IsReduced V := AlgebraicGeometry.isReduced_of_smooth_of_field (j ≫ jCompl i ≫ g)
  obtain ⟨W, h, hh, B, iB, iKB, iFT, D, e, u, q, he, hu, hW, ⟨w, rfl⟩, hq, hfu, hfac, hπ⟩ :=
    WeilConjectures.PoincareDuality.FundSucc.exists_local_elemFib_prime (j ≫ jCompl i ≫ g) d v
  have := hh; have := he; have := hu; have := hW; have := hq
  have hw : IsClosed ({w} : Set W) := by
    have hpre := hv.preimage h.continuous
    have hinj := (Scheme.Hom.isOpenEmbedding h).injective
    convert hpre using 1
    ext x
    simp [hinj.eq_iff]
  exact lerayStep ℓ d hd hℓ g i hproj V j ν (h w) W h B D e q hfac w rfl hw
    (fun W₀ j₀ _ _ w₀ hw₀ ν ↦ relStep ℓ D e hℓ u hfu hπ j₀ ν w₀ hw₀)
end FundSucc
end PoincareDuality
end WeilConjectures
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem fundamental_lemma_zero : FundamentalLemma ℓ 0 := by
  intro K _ _ hℓ Xb Zc g i _ _ hproj _ V j _ ν v _
  haveI : IsLocallyNoetherian Xb := LocallyOfFiniteType.isLocallyNoetherian (f := g)
  obtain ⟨R, ι, hι, hv, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (x := v) trivial
  refine ⟨Spec R, ι, inferInstance, inferInstance, hv, fun q hq ↦ ?_⟩
  have hF : IsConstructibleTorsion (shriekGen ℓ (ι ≫ j) ν) :=
    isConstructibleTorsion_shriekGen_of_isAffine ℓ (ι ≫ j) ν
  have hv' := hc_vanishing ℓ i g hℓ hproj 0 _ hF ⟨ν + 1, shriekGen_torsion ℓ (ι ≫ j) ν⟩ q (by omega)
  exact AddMonoidHom.ext fun x ↦ (congrArg _ (@Subsingleton.elim _ hv' x 0)).trans (map_zero _)

theorem fundamental_lemma_curve : FundamentalLemma ℓ 1 :=

  WeilConjectures.PoincareDuality.fundamental_lemma_curve_prime ℓ

theorem fundamental_lemma_succ (d : ℕ) (h : FundamentalLemma ℓ d) : FundamentalLemma ℓ (d + 1) :=

  FundSucc.fundamental_lemma_succ' ℓ d h

theorem fundamental_lemma : ∀ d, FundamentalLemma ℓ d
  | 0 => fundamental_lemma_zero ℓ
  | 1 => fundamental_lemma_curve ℓ
  | d + 2 => fundamental_lemma_succ ℓ (d + 1) (fundamental_lemma (d + 1))

theorem constructiblePoincareDim (d : ℕ) : ConstructiblePoincareDim ℓ d := by
  intro K _ _ hℓ Xb Zc g i _ _ hproj _

  haveI : IsLocallyNoetherian Xb := LocallyOfFiniteType.isLocallyNoetherian (f := g)
  haveI : CompactSpace Xb := QuasiCompact.compactSpace_of_compactSpace g
  haveI : CompactSpace (openCompl i).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (jCompl i)
  haveI : AlgebraicGeometry.IsNoetherian (openCompl i).toScheme := ⟨⟩
  obtain ⟨Tr, h0⟩ := exists_trace_deg0 ℓ g i hℓ hproj d
  exact ⟨Tr, traceDuality_of_generators ℓ i d Tr h0
    (fun F hF hN ↦ exists_epi_shriekGen ℓ i F hF hN)
    (fun F hF hN s hs y ↦ ext_effaceable ℓ i F hF hN s hs y)
    (fun F hF hN r hr α ↦ hc_effaceable ℓ i g hℓ hproj d (fundamental_lemma ℓ d) F hF hN r hr α)
    (fun F hF hN r hr ↦ hc_vanishing ℓ i g hℓ hproj d F hF hN r hr)⟩

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Duality

private theorem constructible_of_finiteLocalPresentation
    {X : Scheme.{0}} {F : SmallEtaleAbelianSheaf X}
    (hF : IsFiniteLocallyConstant F) : IsConstructibleTorsion F := by
  obtain ⟨presentation⟩ := hF
  intro U
  refine ⟨ConstructibleEtaleStratification.single U.1.toScheme, ?_⟩
  intro index
  exact ⟨WeilConjectures.Etale.FiniteLocalPresentation.baseChange
    (WeilConjectures.Etale.FiniteLocalPresentation.baseChange presentation U.1.ι)
    (𝟙 U.1.toScheme)⟩

end WeilConjectures.Duality

open WeilConjectures WeilConjectures.Duality in

/-- Poincaré duality in dimension d -/
theorem _root_.solution
    (ell : ℕ) [Fact ell.Prime] (d : ℕ) :
    WeilConjectures.PoincareDuality.PoincareDim ell d := by
  intro K fieldK algClosedK hEll Xb Zc g i closedI properG hproj smoothU
  obtain ⟨Tr, h⟩ := WeilConjectures.PoincareDuality.constructiblePoincareDim ell d
    K hEll Xb Zc g i hproj
  exact ⟨Tr, fun F hF hN => h F (constructible_of_finiteLocalPresentation hF) hN⟩

end

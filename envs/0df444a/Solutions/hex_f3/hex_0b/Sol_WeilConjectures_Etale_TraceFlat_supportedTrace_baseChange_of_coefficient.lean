-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.supportedTrace_baseChange_of_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:59:42.588032+00:00
-- url     : https://prove2.me/submissions/e01c8dd9-c9aa-49f5-8e18-d92ad1dbc5ee

import Mathlib
import Definitions.hex_73.hex_62.Def_WeilConjectures_Etale_TraceFlatChangeHeavy
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Theorems.hex_36.hex_37.Thm_WeilConjectures_Etale_TraceFlat_componentIso_baseChange
import Theorems.hex_99.hex_d9.Thm_WeilConjectures_Etale_stalkHom_bcMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.supportedTrace_baseChange_of_coefficient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite


namespace WeilConjectures.Etale.TraceFlat

variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]

local notation "S" => (smallEtalePullback (j ≫ p) ⋙ shriek j) ⋙ smallEtalePushforward p

variable (F : SmallEtaleAbelianSheaf Y)

set_option backward.isDefEq.respectTransparency.types false in

theorem supportedTrace_stalk {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((supportedTrace j p).app F) =
      supportedWeightedStalkTrace j p s F := by
  let pt := Scheme.pointSmallEtale s
  let τ := (supportedTrace j p).app F
  let α := (supportedToAmbient j p).app F
  apply pt.presheafFiber_hom_ext
  intro V x
  ext a
  have hτ := pt.toPresheafFiber_naturality_apply τ.hom V x a
  have hα := pt.toPresheafFiber_naturality_apply α.hom V x a
  exact hτ.trans (((exists_supportedTraceSection j p F V a).choose_spec K s x).trans
    (congrArg (fun z ↦ weightedStalkTrace p s F (fibreWeight p s) z) hα.symm))

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)

namespace WeilConjectures.Etale.TraceFlat

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
  {i : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback i f' f v)
  {K : Type} [Field K] [IsAlgClosed K]
  (s : Spec (.of K) ⟶ Y') (t' : FibPt f' s)

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "pt" => Scheme.pointSmallEtale

set_option backward.isDefEq.respectTransparency.types false in

theorem stalkMap_baseChange (G : SmallEtaleAbelianSheaf X) :
    (sheafFiberPullbackIso v s).hom.app ((PF f).obj G) ≫
      (pt s).sheafFiber.map ((bcMap h).app G) ≫
      stalkMap f' s ((PB i).obj G) t' =
    stalkMap f (s ≫ v) G (fibPtEquiv h s t') ≫
      (sheafFiberPullbackIso i t'.val).hom.app G := by
  ext z
  exact stalkHom_bcMap h s G z t'

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Additivity (sqPullIso)


namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "pt" => Scheme.pointSmallEtale

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
  {i : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback i f' f v)
  (F : SmallEtaleAbelianSheaf Y)

section Stalk

variable {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y')

set_option backward.isDefEq.respectTransparency.types false in
private theorem traceComponent_baseChange (t' : FibPt f' s) :
    traceComponent f (s ≫ v) F (fibPtEquiv h s t') ≫ (sheafFiberPullbackIso v s).hom.app F =
    (sheafFiberPullbackIso v s).hom.app ((PF f).obj ((PB f).obj F)) ≫
      (pt s).sheafFiber.map ((bcMap h).app ((PB f).obj F)) ≫
      (pt s).sheafFiber.map ((PF f').map ((sqPullIso f v f' i h.w.symm).hom.app F)) ≫
      traceComponent f' s ((PB v).obj F) t' := by
  let t := fibPtEquiv h s t'
  let G := (PB f).obj F
  let F' := (PB v).obj F
  let I := componentIso f (s ≫ v) F t
  let I' := componentIso f' s F' t'
  let α := (sqPullIso f v f' i h.w.symm).hom.app F
  let S := (pt s).sheafFiber (A := Ab.{1})
  let T := (pt t'.val).sheafFiber (A := Ab.{1})
  let χ := (sheafFiberPullbackIso i t'.val).hom.app G
  let ψ := (sheafFiberPullbackIso v s).hom
  let b := S.map ((bcMap h).app G)
  let m := stalkMap f (s ≫ v) G t
  let m' := stalkMap f' s ((PB i).obj G) t'
  let n := stalkMap f' s ((PB f').obj F') t'
  have he : I.inv ≫ χ ≫ T.map α = ψ.app F ≫ I'.inv := componentIso_baseChange h s t' F
  have he' : I.hom ≫ ψ.app F = χ ≫ T.map α ≫ I'.hom := by
    calc
      _ = I.hom ≫ (ψ.app F ≫ I'.inv) ≫ I'.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by
        rw [← he]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rfl
  have hb : ψ.app ((PF f).obj G) ≫ b ≫ m' = m ≫ χ := stalkMap_baseChange h s t' G
  have hn : S.map ((PF f').map α) ≫ n = m' ≫ T.map α :=
    CurveTrace.finiteStalkMap_naturality f' s α t'
  change (m ≫ I.hom) ≫ ψ.app F =
    ψ.app ((PF f).obj G) ≫ b ≫ S.map ((PF f').map α) ≫ (n ≫ I'.hom)
  calc
    _ = m ≫ (I.hom ≫ ψ.app F) := Category.assoc _ _ _
    _ = m ≫ χ ≫ T.map α ≫ I'.hom := congrArg (fun k ↦ m ≫ k) he'
    _ = (m ≫ χ) ≫ T.map α ≫ I'.hom := (Category.assoc _ _ _).symm
    _ = (ψ.app ((PF f).obj G) ≫ b ≫ m') ≫ T.map α ≫ I'.hom :=
      congrArg (fun k ↦ k ≫ T.map α ≫ I'.hom) hb.symm
    _ = _ := by simp only [Category.assoc, reassoc_of% hn]

variable [IsFinite f] [IsFinite f']

set_option backward.isDefEq.respectTransparency.types false in

theorem weightedStalkTrace_baseChange :
    weightedStalkTrace f (s ≫ v) F (fibreWeight f (s ≫ v)) ≫ (sheafFiberPullbackIso v s).hom.app F =
    (sheafFiberPullbackIso v s).hom.app ((PF f).obj ((PB f).obj F)) ≫
      (pt s).sheafFiber.map ((bcMap h).app ((PB f).obj F)) ≫
      (pt s).sheafFiber.map ((PF f').map ((sqPullIso f v f' i h.w.symm).hom.app F)) ≫
      weightedStalkTrace f' s ((PB v).obj F) (fibreWeight f' s) := by
  classical
  let : Finite (FibPt f (s ≫ v)) := fibPt_finite
  let : Finite (FibPt f' s) := fibPt_finite
  let : Fintype (FibPt f (s ≫ v)) := Fintype.ofFinite _
  let : Fintype (FibPt f' s) := Fintype.ofFinite _
  simp only [weightedStalkTrace, finsum_eq_sum_of_fintype, Preadditive.sum_comp,
    Preadditive.comp_sum, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  apply (Fintype.sum_equiv (fibPtEquiv h s) _ _ ?_).symm
  intro t'
  rw [fibreWeight_baseChange f f' s h, traceComponent_baseChange h F s t']

end Stalk

variable [IsFinite f] [IsFinite f'] [Flat f] [LocallyOfFinitePresentation f]
  [Flat f'] [LocallyOfFinitePresentation f']

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "pt" => Scheme.pointSmallEtale

variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P)
  (p : P ⟶ Y)
  (j' : U' ⟶ P')
  (p' : P' ⟶ Y')
  [IsOpenImmersion j]
  [IsOpenImmersion j']
  [IsFinite p]
  [IsFinite p']
  {i : P' ⟶ P}
  {v : Y' ⟶ Y}
  (hP : IsPullback i p' p v)
  (F : SmallEtaleAbelianSheaf Y)

local notation "D" => (Functor.obj (PB (j ≫ p) ⋙ shriek j) F)
local notation "D'" => (Functor.obj (PB (j' ≫ p') ⋙ shriek j') (Functor.obj (PB v) F))

variable [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]

set_option backward.isDefEq.respectTransparency.types false in

/-- The supported trace commutes with base change -/
theorem _root_.solution
    (c : (PB i).obj D ⟶ D')
    (hforget : (PB i).map ((forgetSupport j p).app F) ≫ (sqPullIso p v p' i hP.w.symm).hom.app F =
      c ≫
        (forgetSupport j' p').app ((PB v).obj F)) :
    (PB v).map ((supportedTrace j p).app F) =
      (bcMap hP).app D ≫ (PF p').map (c) ≫
        (supportedTrace j' p').app ((PB v).obj F) := by
  let G := (PB p).obj F
  let F' := (PB v).obj F
  let B := (PF p).obj D
  let A := (PF p).obj G
  let τ : B ⟶ F := (supportedTrace j p).app F
  let τ' : (PF p').obj D' ⟶ F' := (supportedTrace j' p').app F'
  let ρ : D ⟶ G := (forgetSupport j p).app F
  let ρ' : D' ⟶ (PB p').obj F' := (forgetSupport j' p').app F'
  let e := (sqPullIso p v p' i hP.w.symm).hom.app F
  let a : (PB v).obj B ⟶ (PF p').obj D' := (bcMap hP).app D ≫ (PF p').map c
  let b : (PB v).obj A ⟶ (PF p').obj ((PB p').obj F') := (bcMap hP).app G ≫ (PF p').map e
  let L : (PB v).obj B ⟶ F' := (PB v).map τ
  let R : (PB v).obj B ⟶ F' := a ≫ τ'
  have hcomm : (PB v).map ((PF p).map ρ) ≫ b = a ≫ (PF p').map ρ' := by
    change (PB v).map ((PF p).map ρ) ≫ (bcMap hP).app G ≫ (PF p').map e =
      ((bcMap hP).app D ≫ (PF p').map c) ≫ (PF p').map ρ'
    have hn : (PB v).map ((PF p).map ρ) ≫ (bcMap hP).app G =
        (bcMap hP).app D ≫ (PF p').map ((PB i).map ρ) := (bcMap hP).naturality ρ
    rw [reassoc_of% hn, Category.assoc ((bcMap hP).app D), ← Functor.map_comp, ← Functor.map_comp, hforget]
    rfl
  have key (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y') :
      (pt s).sheafFiber.map L = (pt s).sheafFiber.map R := by
    let S := (pt s).sheafFiber (A := Ab.{1})
    let S₀ := (pt (s ≫ v)).sheafFiber (A := Ab.{1})
    let ψ := (sheafFiberPullbackIso v s).hom
    let w := weightedStalkTrace p (s ≫ v) F (fibreWeight p (s ≫ v))
    let w' := weightedStalkTrace p' s F' (fibreWeight p' s)
    have hL : S₀.map τ ≫ ψ.app F = ψ.app B ≫ S.map L := ψ.naturality τ
    have hρ : S₀.map ((PF p).map ρ) ≫ ψ.app A =
        ψ.app B ≫ S.map ((PB v).map ((PF p).map ρ)) := ψ.naturality ((PF p).map ρ)
    have hτ : S₀.map τ = S₀.map ((PF p).map ρ) ≫ w :=
      supportedTrace_stalk j p F (s ≫ v)
    have hτ' : S.map τ' = S.map ((PF p').map ρ') ≫ w' :=
      supportedTrace_stalk j' p' F' s
    have hw : w ≫ ψ.app F = ψ.app A ≫ S.map b ≫ w' := by
      simpa only [b, Functor.map_comp, Category.assoc] using weightedStalkTrace_baseChange hP F s
    have hc : S.map ((PB v).map ((PF p).map ρ)) ≫ S.map b =
        S.map a ≫ S.map ((PF p').map ρ') := by
      simp only [← Functor.map_comp, hcomm]
    change S.map L = S.map R
    apply (cancel_epi (ψ.app B)).1
    rw [← hL, hτ, Category.assoc, hw, reassoc_of% hρ, reassoc_of% hc]
    simp only [R, Functor.map_comp, hτ', Category.assoc]
  change L = R
  have hP' := isConservative_pointSmallEtale_ulift (fun x : Y' ↦ algPt Y' x) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, algPt_default _ x⟩)
  apply (hP'.jointlyFaithful (A := Ab.{1})).map_injective
  rintro ⟨_, ⟨x⟩⟩
  change (Point.ulift.{0, 1} (pt (algPt Y' x))).sheafFiber.map L =
    (Point.ulift.{0, 1} (pt (algPt Y' x))).sheafFiber.map R
  rw [← cancel_mono ((sheafFiberUliftIso _).hom.app _), NatTrans.naturality, NatTrans.naturality, key]

end WeilConjectures.Etale.TraceFlat
end

end

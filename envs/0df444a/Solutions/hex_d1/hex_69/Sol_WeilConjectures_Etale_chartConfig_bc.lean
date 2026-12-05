-- Prove2me | solution 1 for WeilConjectures.Etale.chartConfig_bc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:48.637755+00:00
-- url     : https://prove2.me/submissions/2953a2c9-ff76-4b87-93c6-ac2efa3afe99

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
import Theorems.hex_b0.hex_12.Thm_WeilConjectures_Etale_P1_baseChange_isPullback
import Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartConfig_bc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

namespace WeilConjectures.Etale

private theorem stageLocallyProjective {K : Type} [Field K] {P' P S' S : Scheme.{0}}
    {v : P' ⟶ P} {f' : P' ⟶ S'} {f : P ⟶ S} {σ : S' ⟶ S}
    (h : IsPullback v f' f σ) (w : S ⟶ Spec (.of K)) [LocallyOfFiniteType (σ ≫ w)]
    (hp : LocallyProjective K f) : LocallyProjective K f' := by
  let hpb := IsPullback.of_hasPullback σ f
  let E := h.flip.isoIsPullback S' P hpb
  have hE : E.hom ≫ pullback.fst σ f = f' := IsPullback.isoIsPullback_hom_fst S' P h.flip hpb
  rw [← hE]
  exact WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed E.hom
    (WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst σ f w hp)

set_option backward.isDefEq.respectTransparency.types false in

/-- The chart of an elementary fibration after base change to a stage -/
theorem _root_.solution {K : Type} [Field K] {B A' : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : B →+* A')
    (hφ : φ.comp (algebraMap K B) = algebraMap K A') (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] (u : W ⟶ 𝔸¹[B]) [AlgebraicGeometry.Etale u]
    (hu : e ≫ D.f = u ≫ piA1 B) (hπ : e ≫ D.π = u ≫ P1.ιU B)
    (hpP : LocallyProjective K D.π) (hf : LocallyProjective K D.f) :
    ∃ (M' : Scheme.{0}) (i' : bcW D e φ ⟶ M') (t' : M' ⟶ bcP D φ) (r' : M' ⟶ 𝔸¹[A'])
      (pΓ' : bcP D φ ⟶ P1 A') (vM : M' ⟶ pullback D.π (P1.ιU B))
      (uA : 𝔸¹[A'] ⟶ 𝔸¹[B]) (g' : P1 A' ⟶ P1 B),
      IsOpenImmersion i' ∧ IsOpenImmersion t' ∧ IsFinite r' ∧ IsFinite pΓ' ∧
      Flat (i' ≫ r') ∧ LocallyOfFinitePresentation (i' ≫ r') ∧ LocallyQuasiFinite (i' ≫ r') ∧
      Flat ((i' ≫ t') ≫ pΓ') ∧ LocallyOfFinitePresentation ((i' ≫ t') ≫ pΓ') ∧
      TopologicalSpace.NoetherianSpace (bcW D e φ) ∧
      IsProper (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))) ∧
      LocallyProjective K pΓ' ∧ LocallyProjective K r' ∧
      LocallyProjective K (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))) ∧
      (∀ y : 𝔸¹[A'], topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ 0) ∧
      i' ≫ t' = bcE D e φ ∧
      pΓ' ≫ P1.π A' = pullback.snd D.f (Spec.map (CommRingCat.ofHom φ)) ∧
      IsPullback t' r' pΓ' (P1.ιU A') ∧
      (i' ≫ t') ≫ pΓ' = (i' ≫ r') ≫ P1.ιU A' ∧
      bcE D e φ ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom φ)) =
        (i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A' →+* Polynomial A')) ∧
      IsPullback (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ)))) i'
        (pullback.lift e u hπ) vM ∧
      IsPullback vM r' (pullback.snd D.π (P1.ιU B)) uA ∧
      IsPullback uA (P1.ιU A') (P1.ιU B) g' ∧
      IsPullback g' (P1.π A') (P1.π B) (Spec.map (CommRingCat.ofHom φ)) := by
  obtain ⟨g', hJ, hP⟩ := P1_baseChange_isPullback φ
  let σ := Spec.map (CommRingCat.ofHom φ)
  let uA := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))
  let vP := pullback.fst D.f σ
  let f' := pullback.snd D.f σ
  let vX := pullback.fst e vP
  let a' := bcE D e φ
  let t := pullback.fst D.π (P1.ιU B)
  let r := pullback.snd D.π (P1.ιU B)
  let i := pullback.lift e u hπ
  have hiT : i ≫ t = e := pullback.lift_fst _ _ _
  have hiR : i ≫ r = u := pullback.lift_snd _ _ _
  have hF : IsPullback vP f' D.f σ := IsPullback.of_hasPullback D.f σ
  have hX : IsPullback vX a' e vP := IsPullback.of_hasPullback e vP
  let pΓ' : bcP D φ ⟶ P1 A' := hP.lift (vP ≫ D.π) f' (by
    rw [Category.assoc, D.fac, hF.w])
  have hpΓg : pΓ' ≫ g' = vP ≫ D.π := hP.lift_fst _ _ _
  have hpΓπ : pΓ' ≫ P1.π A' = f' := hP.lift_snd _ _ _
  have hvP : IsPullback vP pΓ' D.π g' := by
    refine IsPullback.of_bot ?_ hpΓg.symm hP
    rw [hpΓπ, D.fac]
    exact hF
  have hA : IsPullback t r D.π (P1.ιU B) := IsPullback.of_hasPullback _ _
  let r' := pullback.fst uA r
  let vM := pullback.snd uA r
  have hvM : IsPullback vM r' r uA := (IsPullback.of_hasPullback uA r).flip
  let t' : pullback uA r ⟶ bcP D φ := hvP.lift (vM ≫ t) (r' ≫ P1.ιU A') (by
    rw [Category.assoc, hA.w, ← Category.assoc, hvM.w, Category.assoc, hJ.w, Category.assoc])
  have htV : t' ≫ vP = vM ≫ t := hvP.lift_fst _ _ _
  have htP : t' ≫ pΓ' = r' ≫ P1.ιU A' := hvP.lift_snd _ _ _
  have hA' : IsPullback t' r' pΓ' (P1.ιU A') := by
    apply IsPullback.of_right _ htP hvP
    rw [htV, ← hJ.w]
    exact hvM.paste_horiz hA
  have hMt : IsPullback vM t' t vP := by
    apply IsPullback.of_bot _ htV.symm hvP
    rw [htP, hA.w]
    exact hvM.paste_vert hJ
  let i' : bcW D e φ ⟶ pullback uA r := hMt.lift (vX ≫ i) a' (by
    rw [Category.assoc, hiT, hX.w])
  have hiM : i' ≫ vM = vX ≫ i := hMt.lift_fst _ _ _
  have hiT' : i' ≫ t' = a' := hMt.lift_snd _ _ _
  have hvX : IsPullback vX i' i vM := by
    apply IsPullback.of_bot _ hiM.symm hMt
    rw [hiT', hiT]
    exact hX
  have hXr : IsPullback vX (i' ≫ r') u uA := by
    rw [← hiR]
    exact hvX.paste_vert hvM
  have hXΓ : IsPullback vX ((i' ≫ t') ≫ pΓ') (e ≫ D.π) g' := by
    rw [hiT']
    exact hX.paste_vert hvP
  have hΓ' : (i' ≫ t') ≫ pΓ' = (i' ≫ r') ≫ P1.ιU A' := by
    simp only [Category.assoc, htP]
  have hfac' : a' ≫ f' = (i' ≫ r') ≫ piA1 A' := by
    rw [← hiT', ← hpΓπ, ← Category.assoc, hΓ', Category.assoc, P1.ιU_π]
  have : IsOpenImmersion i := by
    have : IsOpenImmersion (i ≫ t) := by rw [hiT]; infer_instance
    exact IsOpenImmersion.of_comp i t
  have : IsFinite r := inferInstanceAs (IsFinite (pullback.snd D.π (P1.ιU B)))
  have : IsOpenImmersion i' := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hvX inferInstance
  have : IsOpenImmersion t := inferInstanceAs (IsOpenImmersion (pullback.fst D.π (P1.ιU B)))
  have : IsOpenImmersion t' := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hMt inferInstance
  have : IsFinite r' := MorphismProperty.of_isPullback (P := @IsFinite) hvM inferInstance
  have : IsFinite pΓ' := MorphismProperty.of_isPullback (P := @IsFinite) hvP inferInstance
  have : AlgebraicGeometry.Etale (i' ≫ r') :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) hXr inferInstance
  have : Flat (e ≫ D.π) := by rw [hπ]; infer_instance
  have : LocallyOfFinitePresentation (e ≫ D.π) := by rw [hπ]; infer_instance
  have : IsProper D.f := by rw [← D.fac]; infer_instance
  have hf' : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) hF inferInstance
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing K A'
  have : IsLocallyNoetherian (bcP D φ) := LocallyOfFiniteType.isLocallyNoetherian f'
  have : CompactSpace ↥(bcP D φ) := QuasiCompact.compactSpace_of_compactSpace f'
  have : IsNoetherian (bcP D φ) := {}
  have : IsOpenImmersion a' := inferInstanceAs (IsOpenImmersion (bcE D e φ))
  have hn : TopologicalSpace.NoetherianSpace (bcW D e φ) :=
    a'.isOpenEmbedding.isInducing.noetherianSpace
  let kB := Spec.map (CommRingCat.ofHom (algebraMap K B))
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A'))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : LocallyOfFiniteType (σ ≫ kB) := by
    change LocallyOfFiniteType (_ ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)))
    dsimp only [σ]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
    infer_instance
  have : LocallyOfFiniteType (g' ≫ P1.π B ≫ kB) := by
    rw [← Category.assoc, hP.w, Category.assoc]
    infer_instance
  have hpP' : LocallyProjective K pΓ' := stageLocallyProjective hvP (P1.π B ≫ kB) hpP
  have hpr' : LocallyProjective K r' := locallyProjective_of_finite_spec K (Polynomial A') r'
  have hpf' : LocallyProjective K f' := stageLocallyProjective hF kB hf
  have hd₀ (y : 𝔸¹[A']) : topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ 0 := by
    have hdis := (i' ≫ r').isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((i' ≫ r').base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  exact ⟨_, i', t', r', pΓ', vM, uA, g', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) hXΓ inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hXΓ inferInstance,
    hn, hf', hpP', hpr', hpf', hd₀, hiT', hpΓπ, hA', hΓ', hfac', hvX, hvM, hJ, hP⟩

end WeilConjectures.Etale
end

end

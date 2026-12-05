-- Prove2me | solution 1 for WeilConjectures.Etale.chartConfig_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:43.363947+00:00
-- url     : https://prove2.me/submissions/bfae1b88-6d50-4bb7-b9df-9e33d17c53e5

import Mathlib
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf
import Theorems.hex_b0.hex_12.Thm_WeilConjectures_Etale_P1_baseChange_isPullback
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartConfig_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Base change of a chart along a ring map -/
theorem _root_.solution {K : Type} [Field K] {A B : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (φ : A →+* B)
    (hφ : φ.comp (algebraMap K A) = algebraMap K B)
    {X M P : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hpP : LocallyProjective K pΓ) (hA : IsPullback t r pΓ (P1.ιU A)) :
    ∃ (X' M' P' : Scheme.{0}) (i' : X' ⟶ M') (t' : M' ⟶ P') (r' : M' ⟶ 𝔸¹[B]) (pΓ' : P' ⟶ P1 B)
      (vX : X' ⟶ X) (vM : M' ⟶ M) (vP : P' ⟶ P) (g' : P1 B ⟶ P1 A),
      IsOpenImmersion i' ∧ IsOpenImmersion t' ∧ IsFinite r' ∧ IsFinite pΓ' ∧
      Flat (i' ≫ r') ∧ LocallyOfFinitePresentation (i' ≫ r') ∧ LocallyQuasiFinite (i' ≫ r') ∧
      Flat ((i' ≫ t') ≫ pΓ') ∧ LocallyOfFinitePresentation ((i' ≫ t') ≫ pΓ') ∧
      TopologicalSpace.NoetherianSpace X' ∧ LocallyProjective K pΓ' ∧
      IsPullback t' r' pΓ' (P1.ιU B) ∧
      IsPullback vX i' i vM ∧
      IsPullback vM r' r (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) (P1.ιU B) (P1.ιU A) g' ∧
      IsPullback g' (P1.π B) (P1.π A) (Spec.map (CommRingCat.ofHom φ)) ∧
      IsPullback vX (i' ≫ t') (i ≫ t) vP ∧
      IsPullback vP (pΓ' ≫ P1.π B) (pΓ ≫ P1.π A) (Spec.map (CommRingCat.ofHom φ)) ∧
      IsPullback vP pΓ' pΓ g' := by
  obtain ⟨g', hJ, hP⟩ := P1_baseChange_isPullback φ
  set uA := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) with huA

  have hvP : IsPullback (pullback.snd g' pΓ) (pullback.fst g' pΓ) pΓ g' :=
    (IsPullback.of_hasPullback g' pΓ).flip

  have hvM : IsPullback (pullback.snd uA r) (pullback.fst uA r) r uA :=
    (IsPullback.of_hasPullback uA r).flip
  have hw : (pullback.fst uA r ≫ P1.ιU B) ≫ g' = (pullback.snd uA r ≫ t) ≫ pΓ := by
    rw [Category.assoc, ← hJ.w, ← Category.assoc, ← hvM.w, Category.assoc, Category.assoc, hA.w]
  let t' : pullback uA r ⟶ pullback g' pΓ :=
    pullback.lift (pullback.fst uA r ≫ P1.ιU B) (pullback.snd uA r ≫ t) hw
  have ht'1 : t' ≫ pullback.fst g' pΓ = pullback.fst uA r ≫ P1.ιU B := pullback.lift_fst _ _ _
  have ht'2 : t' ≫ pullback.snd g' pΓ = pullback.snd uA r ≫ t := pullback.lift_snd _ _ _

  have hout : IsPullback (t' ≫ pullback.snd g' pΓ) (pullback.fst uA r) pΓ (P1.ιU B ≫ g') := by
    rw [ht'2, ← hJ.w]; exact hvM.paste_horiz hA
  have hA' : IsPullback t' (pullback.fst uA r) (pullback.fst g' pΓ) (P1.ιU B) :=
    IsPullback.of_right hout ht'1 hvP

  have hvert : IsPullback (pullback.snd uA r) (t' ≫ pullback.fst g' pΓ) (t ≫ pΓ) g' := by
    rw [ht'1, hA.w]; exact hvM.paste_vert hJ
  have htt : IsPullback (pullback.snd uA r) t' t (pullback.snd g' pΓ) :=
    IsPullback.of_bot hvert ht'2.symm hvP

  have hvX : IsPullback (pullback.snd (pullback.snd uA r) i) (pullback.fst (pullback.snd uA r) i) i
      (pullback.snd uA r) := (IsPullback.of_hasPullback _ i).flip
  have hXt := hvX.paste_vert htt
  have hXr := hvX.paste_vert hvM
  have hXp := hXt.paste_vert hvP
  have hPπ := hvP.paste_vert hP
  have : IsOpenImmersion (pullback.fst (pullback.snd uA r) i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hvX inferInstance
  have : IsOpenImmersion t' := MorphismProperty.of_isPullback (P := @IsOpenImmersion) htt inferInstance
  have : IsFinite (pullback.fst uA r) := MorphismProperty.of_isPullback (P := @IsFinite) hvM inferInstance
  have : IsFinite (pullback.fst g' pΓ) := MorphismProperty.of_isPullback (P := @IsFinite) hvP inferInstance

  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : LocallyOfFiniteType (pullback.fst (pullback.snd uA r) i ≫ pullback.fst uA r) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hXr inferInstance
  have : IsLocallyNoetherian (pullback (pullback.snd uA r) i) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (pullback.snd uA r) i ≫ pullback.fst uA r)
  have : QuasiCompact uA := inferInstance
  have : QuasiCompact (pullback.snd (pullback.snd uA r) i) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hXr.flip inferInstance
  have : CompactSpace ↥(pullback (pullback.snd uA r) i : Scheme.{0}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (pullback.snd uA r) i)
  have : IsNoetherian (pullback (pullback.snd uA r) i) := {}

  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : LocallyOfFiniteType (g' ≫ P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [← Category.assoc, hP.w, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
    infer_instance
  have hpP' : LocallyProjective K (pullback.fst g' pΓ) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst g' pΓ
      (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) hpP
  refine ⟨_, _, _, pullback.fst (pullback.snd uA r) i, t', pullback.fst uA r, pullback.fst g' pΓ,
    pullback.snd (pullback.snd uA r) i, pullback.snd uA r, pullback.snd g' pΓ, g',
    inferInstance, inferInstance, inferInstance, inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) hXr inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hXr inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) hXr inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) hXp inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hXp inferInstance,
    inferInstance, hpP', hA', hvX, hvM, hJ, hP, hXt, hPπ, hvP⟩

end WeilConjectures.Etale
end

end

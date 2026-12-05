-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChartData_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:48.163375+00:00
-- url     : https://prove2.me/submissions/e6ac339b-50bd-43bd-a9e4-14ceb5620099

import Mathlib
import Definitions.hex_b2.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel
import Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChartData_fibre`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- Base change data for the square (2.9.3) along a $K$-point -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K]
    {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (ψ : A →ₐ[K] A') (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) = u)
    (hue : Etale u) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (u' : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of (MvPolynomial (Fin e) A)))
    (hψ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) ψ.toRingHom)) = u')
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u']
    (m' : Model u') [IsFinite m'.p]
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin e) A)))))
    (hC : LocallyProjective K C.p)
    (m : Model u) [IsFinite m.p]
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {vPC : C'.P ⟶ C.P} (hJC : IsPullback u' C'.j C.j vPC) (hPC : IsPullback vPC C'.p C.p u)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of A)}
    (hf : u' ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin e) A))) = f)
    (hf' : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p) (φ : A →ₐ[K] K) :
    ∃ (B' : Type) (_ : CommRing B') (_ : Algebra K B') (_ : Algebra.FiniteType K B')
      (φ' : A' →ₐ[K] B') (ψB : K →ₐ[K] B') (uB : Spec (.of B') ⟶ Spec (.of K))
      (u'B : Spec (.of (MvPolynomial (Fin e) B')) ⟶ Spec (.of (MvPolynomial (Fin e) K)))
      (m'B : Model u'B) (CB : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))))
      (mB : Model uB) (C'B : Model (Spec.map (CommRingCat.ofHom (algebraMap B' (MvPolynomial (Fin e) B')))))
      (fB : Spec (.of (MvPolynomial (Fin e) B')) ⟶ Spec (.of K)) (cB : Model fB)
      (vPCB : C'B.P ⟶ CB.P) (vPa : m'B.P ⟶ m'.P) (vPC0 : CB.P ⟶ C.P) (vQ : mB.P ⟶ m.P)
      (vPC' : C'B.P ⟶ C'.P) (vPc : cB.P ⟶ c.P),
      Spec.map (CommRingCat.ofHom ψB.toRingHom) = uB ∧ Etale uB ∧ Flat uB ∧
      LocallyOfFinitePresentation uB ∧ LocallyQuasiFinite uB ∧
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) ψB.toRingHom)) = u'B ∧ Flat u'B ∧
      LocallyOfFinitePresentation u'B ∧ LocallyQuasiFinite u'B ∧
      TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) B'))) ∧
      IsFinite m'B.p ∧ LocallyProjective K m'B.p ∧ LocallyProjective K CB.p ∧ IsFinite mB.p ∧
      LocallyProjective K mB.p ∧ LocallyProjective K C'B.p ∧ LocallyProjective K cB.p ∧
      IsPullback u'B C'B.j CB.j vPCB ∧ IsPullback vPCB C'B.p CB.p uB ∧
      u'B ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) = fB ∧
      Spec.map (CommRingCat.ofHom (algebraMap B' (MvPolynomial (Fin e) B'))) ≫ uB = fB ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom))) m'B.j m'.j vPa ∧
      IsPullback vPa m'B.p m'.p (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ.toRingHom))) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ.toRingHom))) CB.j C.j vPC0 ∧
      IsPullback vPC0 CB.p C.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      IsPullback (Spec.map (CommRingCat.ofHom φ'.toRingHom)) mB.j m.j vQ ∧
      IsPullback vQ mB.p m.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom))) C'B.j C'.j vPC' ∧
      IsPullback vPC' C'B.p C'.p (Spec.map (CommRingCat.ofHom φ'.toRingHom)) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom))) cB.j c.j vPc ∧
      IsPullback vPc cB.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  classical

  let iA' : Algebra A A' := ψ.toRingHom.toAlgebra
  let iK : Algebra A K := φ.toRingHom.toAlgebra
  have : IsScalarTower K A A' := IsScalarTower.of_algebraMap_eq (fun r => (ψ.commutes r).symm)
  have : Algebra.FiniteType A A' := Algebra.FiniteType.of_restrictScalars_finiteType K A A'
  have hBft : Algebra.FiniteType K (TensorProduct A K A') := inferInstance
  have hψsmul : ∀ a : A, (ψ a : A') = a • (1 : A') := fun a => by
    rw [Algebra.smul_def, mul_one]; rfl
  have hφsmul : ∀ a : A, (φ a : K) = a • (1 : K) := fun a => by
    rw [Algebra.smul_def, mul_one]; rfl
  let ψB : K →ₐ[K] TensorProduct A K A' := Algebra.ofId K _
  have hcomm0 : ∀ a : A, (1 : K) ⊗ₜ[A] (ψ a) = (φ a) ⊗ₜ[A] (1 : A') := fun a => by
    rw [hψsmul, ← TensorProduct.smul_tmul, ← hφsmul]
  let φ' : A' →ₐ[K] TensorProduct A K A' :=
    { (Algebra.TensorProduct.includeRight : A' →ₐ[A] TensorProduct A K A').toRingHom with
      commutes' := fun r => by
        change (1 : K) ⊗ₜ[A] (algebraMap K A' r) = algebraMap K (TensorProduct A K A') r
        rw [← ψ.commutes r, hcomm0, φ.commutes]
        rfl }
  have hcomm : ∀ a : A, ψB (φ a) = φ' (ψ a) := fun a => by
    change (φ a) ⊗ₜ[A] (1 : A') = (1 : K) ⊗ₜ[A] (ψ a)
    rw [hcomm0]
  have : IsNoetherianRing (TensorProduct A K A') := Algebra.FiniteType.isNoetherianRing K _
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A

  let sφ := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let sφ' := Spec.map (CommRingCat.ofHom φ'.toRingHom)
  let mφ := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ.toRingHom))
  let vX := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom))
  let uB := Spec.map (CommRingCat.ofHom ψB.toRingHom)
  let u'B := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) ψB.toRingHom))
  let πK := Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))
  let πA := Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin e) A)))
  let πA' := Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))
  let πB' := Spec.map (CommRingCat.ofHom (algebraMap (TensorProduct A K A')
    (MvPolynomial (Fin e) (TensorProduct A K A'))))

  have tsq : IsPullback uB sφ' sφ u := by
    have h := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A K A')
    rw [← hψ]
    exact h

  have sqK : IsPullback mφ πK πA sφ := by
    have h := polynomialBaseChange_isPullback (.of A) (.of K) (CommRingCat.ofHom φ.toRingHom) e
    simpa only [CommRingCat.hom_ofHom, ← MvPolynomial.algebraMap_eq] using h
  have sqA' : IsPullback vX πB' πA' sφ' := by
    have h := polynomialBaseChange_isPullback (.of A') (.of (TensorProduct A K A'))
      (CommRingCat.ofHom φ'.toRingHom) e
    simpa only [CommRingCat.hom_ofHom, ← MvPolynomial.algebraMap_eq] using h

  have hE1 : u'B ≫ mφ = vX ≫ u' := by
    rw [← hψ']
    simp only [u'B, mφ, vX, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C]
      exact congrArg MvPolynomial.C (hcomm a)
    · simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_X]
  have hE2 : u'B ≫ πK = πB' ≫ uB := by
    simp only [u'B, πK, πB', uB, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    · simp [MvPolynomial.algebraMap_eq]

  have hX : IsPullback vX (πB' ≫ uB) f sφ := by
    rw [← hf']
    exact sqA'.paste_vert tsq.flip
  have hU : IsPullback vX u'B u' mφ :=
    IsPullback.of_bot (by rw [hE2, hf]; exact hX) hE1.symm sqK

  have mk : ∀ {Y Ys Z Zs : Scheme.{0}} {vY : Ys ⟶ Y} {ws : Ys ⟶ Zs} {w : Y ⟶ Z} {t : Zs ⟶ Z}
      (_ : IsPullback vY ws w t) (a : Model w),
      ∃ (as : Model ws) (vP : as.P ⟶ a.P), IsPullback vY as.j a.j vP ∧ IsPullback vP as.p a.p t ∧
        (LocallyProjective K (pullback.snd a.p t) → LocallyProjective K as.p) := by
    intro Y Ys Z Zs vY ws w t hW a
    have hb : IsPullback (pullback.fst a.p t) (pullback.snd a.p t) a.p t := IsPullback.of_hasPullback _ _
    let js : Ys ⟶ pullback a.p t := pullback.lift (vY ≫ a.j) ws (by rw [Category.assoc, a.fac]; exact hW.w)
    have hJs : IsPullback vY js a.j (pullback.fst a.p t) :=
      IsPullback.of_bot (by rw [pullback.lift_snd, a.fac]; exact hW) (pullback.lift_fst _ _ _).symm hb
    have : IsOpenImmersion js :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) hJs inferInstance
    exact ⟨{ P := pullback a.p t, j := js, p := pullback.snd a.p t, fac := pullback.lift_snd _ _ _ },
      pullback.fst a.p t, hJs, hb, fun h => h⟩
  have lpsnd : ∀ {P Z Zs : Scheme.{0}} (p : P ⟶ Z) (t : Zs ⟶ Z) (w : Z ⟶ Spec (.of K))
      [LocallyOfFiniteType (t ≫ w)], LocallyProjective K p → LocallyProjective K (pullback.snd p t) := by
    intro P Z Zs p t w _ hp
    rw [← pullbackSymmetry_hom_comp_fst]
    exact WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed _
      (WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst t p w hp)
  have lft : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
      (g : R →ₐ[K] S), LocallyOfFiniteType (Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
    intro R S _ _ _ _ _ g
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : g.toRingHom.comp (algebraMap K R) = algebraMap K S := g.comp_algebraMap
    rw [this, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨m'B, vPa, hJa, hPa, -⟩ := mk hU m'
  obtain ⟨CB, vPC0, hJC0, hPC0, hpC0⟩ := mk sqK C
  obtain ⟨mB, vQ, hK, hQ, -⟩ := mk tsq.flip m
  obtain ⟨C'B, vPC', hJC', hPC', hpC'⟩ := mk sqA' C'
  obtain ⟨cB, vPc, hJc, hPc, hpc⟩ := mk hX c
  have hfa : IsFinite m'B.p :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) hPa inferInstance
  have hfm : IsFinite mB.p :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) hQ inferInstance
  have : LocallyOfFiniteType (sφ ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := lft φ
  have : LocallyOfFiniteType (sφ' ≫ Spec.map (CommRingCat.ofHom (algebraMap K A'))) := lft φ'

  have w0 : (vPC' ≫ vPC) ≫ C.p = (C'B.p ≫ uB) ≫ sφ := by
    rw [Category.assoc, hPC.w, ← Category.assoc, hPC'.w, Category.assoc, Category.assoc, tsq.w]
  let vPCB : C'B.P ⟶ CB.P := hPC0.lift (vPC' ≫ vPC) (C'B.p ≫ uB) w0
  have hl1 : vPCB ≫ vPC0 = vPC' ≫ vPC := hPC0.lift_fst _ _ _
  have hl2 : vPCB ≫ CB.p = C'B.p ≫ uB := hPC0.lift_snd _ _ _
  have hPCB : IsPullback vPCB C'B.p CB.p uB :=
    IsPullback.of_right (by rw [hl1, tsq.w]; exact hPC'.paste_horiz hPC) hl2 hPC0
  have wJ : u'B ≫ CB.j = C'B.j ≫ vPCB := by
    refine hPC0.hom_ext ?_ ?_
    · rw [Category.assoc, ← hJC0.w, ← Category.assoc, hE1, Category.assoc, hJC.w, ← Category.assoc,
        hJC'.w, Category.assoc, Category.assoc, hl1]
    · rw [Category.assoc, CB.fac, Category.assoc, hl2, ← Category.assoc, C'B.fac, hE2]
  have hJCB : IsPullback u'B C'B.j CB.j vPCB :=
    IsPullback.of_right (by rw [hE1, hl1]; exact hJC'.paste_horiz hJC) wJ hJC0

  refine ⟨TensorProduct A K A', inferInstance, inferInstance, hBft, φ', ψB, uB, u'B, m'B, CB, mB, C'B,
    πB' ≫ uB, cB, vPCB, vPa, vPC0, vQ, vPC', vPc, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, hfa,
    WeilConjectures.Etale.locallyProjective_of_finite_spec K _ m'B.p,
    hpC0 (lpsnd C.p sφ (Spec.map (CommRingCat.ofHom (algebraMap K A))) hC), hfm, WeilConjectures.Etale.locallyProjective_of_finite_spec K K mB.p,
    hpC' (lpsnd C'.p sφ' (Spec.map (CommRingCat.ofHom (algebraMap K A'))) hC'), hpc (lpsnd c.p sφ (Spec.map (CommRingCat.ofHom (algebraMap K A))) hc), hJCB, hPCB, hE2, rfl,
    hJa, hPa, hJC0, hPC0, hK, hQ, hJC', hPC', hJc, hPc⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) tsq.flip hue
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) tsq.flip inferInstance
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFinitePresentation)
      tsq.flip inferInstance
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyQuasiFinite) tsq.flip
      inferInstance
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hU inferInstance
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFinitePresentation) hU
      inferInstance
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyQuasiFinite) hU inferInstance
  · infer_instance

end WeilConjectures.Etale
end

end

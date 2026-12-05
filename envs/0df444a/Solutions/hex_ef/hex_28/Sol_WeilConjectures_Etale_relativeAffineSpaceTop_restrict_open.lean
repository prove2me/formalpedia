-- Prove2me | solution 1 for WeilConjectures.Etale.relativeAffineSpaceTop_restrict_open
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T06:19:47.230833+00:00
-- url     : https://prove2.me/submissions/0987c6c0-b030-4fda-880a-84e34c331151

import Mathlib
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app
import Theorems.hex_c4.hex_79.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_baseChange
import Theorems.hex_11.hex_a1.Thm_WeilConjectures_Etale_lerayShriekCorner_openCounitLevels
import Theorems.hex_f6.hex_fa.Thm_WeilConjectures_Etale_shriekBaseChange_openCounit_comp

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeAffineSpaceTop_restrict_open`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem higherShriekBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j' p' hJ hP q).app F =
      higherDirectImageBaseChange hP q ((shriek j).obj F) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app F) := by
  simp [higherShriekBaseChange, higherDirectImageBaseChangeNat]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "PB" => smallEtalePullback

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma rt_sheaf_L {W X P P' : Scheme.{0}} (σ' : W ⟶ X) [IsOpenImmersion σ'] (k : X ⟶ P) [IsOpenImmersion k]
    (k' : W ⟶ P') [IsOpenImmersion k'] (v : P' ⟶ P) (hJσ : IsPullback σ' k' k v)
    (hJ' : IsPullback (𝟙 W) k' (σ' ≫ k) v) (L : ℕ ⥤ Ab.{1}) (ν : ℕ) :
    (PB v).map ((shriekCompIso σ' k).hom.app ((L ⋙ Const W).obj ν) ≫
          (shriek k).map ((openCounitConst σ').app (L.obj ν) :
            (shriek σ').obj ((L ⋙ Const W).obj ν) ⟶ (L ⋙ Const X).obj ν)) ≫
        (shriekCartesianIso k v σ' k' hJσ).hom.app ((L ⋙ Const X).obj ν) ≫
          (shriek k').map (constIso σ' (L.obj ν)).hom =
      (shriekCartesianIso (σ' ≫ k) v (𝟙 W) k' hJ').hom.app ((L ⋙ Const W).obj ν) ≫
        (shriek k').map (constIso (𝟙 W) (L.obj ν)).hom :=
  WeilConjectures.Etale.shriekBaseChange_openCounit_comp σ' k k' v hJσ hJ' (L.obj ν)

private lemma rt_bc7 (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    {A' B : Type} [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (e : ℕ) (χ : A' →ₐ[K] B)
    (σ : Spec (.of B) ⟶ Spec (.of A')) (hσ : Spec.map (CommRingCat.ofHom χ.toRingHom) = σ)
    (σ' : Spec (.of (MvPolynomial (Fin e) B)) ⟶ Spec (.of (MvPolynomial (Fin e) A')))
    (hσ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) χ.toRingHom)) = σ')
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    (C'σ : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin e) B)))))
    (hC'σ : LocallyProjective K C'σ.p) {vσ : C'σ.P ⟶ C'.P}
    (hJσ : IsPullback σ' C'σ.j C'.j vσ) (hPσ : IsPullback vσ C'σ.p C'.p σ) (ν : ℕ) :
    (smallEtalePullback σ).map ((relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom.app ν) ≫
        (constIso σ ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ C'.j C'.p C'σ.j C'σ.p hJσ hPσ (2 * e)).app ν ≫
        (relativeAffineSpaceTop ℓ hℓ B e C'σ hC'σ).hom.app ν := by
  subst hσ hσ'
  exact relativeAffineSpaceTop_baseChange ℓ hℓ χ e C' hC' C'σ hC'σ hJσ hPσ ν

set_option backward.isDefEq.respectTransparency.types false in

/-- Restriction of the trace of affine space to an open section -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A' : Type} [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A']
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (e : ℕ)
    (χ : A' →ₐ[K] B)
    (σ : Spec (.of B) ⟶ Spec (.of A')) [IsOpenImmersion σ]
    (hσ : Spec.map (CommRingCat.ofHom χ.toRingHom) = σ)
    (σ' : Spec (.of (MvPolynomial (Fin e) B)) ⟶ Spec (.of (MvPolynomial (Fin e) A'))) [IsOpenImmersion σ']
    (hσ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) χ.toRingHom)) = σ')
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) B)))]
    [IsLocallyNoetherian (Spec (.of A'))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A')))]
    (hS : IsUnit (ℓ : Γ(Spec (.of A'), ⊤)))
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    (C'σ : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin e) B)))))
    (hC'σ : LocallyProjective K C'σ.p) {vσ : C'σ.P ⟶ C'.P}
    (hJσ : IsPullback σ' C'σ.j C'.j vσ) (hPσ : IsPullback vσ C'σ.p C'.p σ)
    (hJ' : IsPullback (𝟙 _) C'σ.j (σ' ≫ C'.j) vσ)
    (hι : LocallyProjective K (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))))
    (hdc : ∀ s : Spec (.of A'), topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {s}) ≤ (e + 0 : ℕ))
    (h₁ : (σ' ≫ C'.j) ≫ C'.p = ((σ' ≫ 𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) ≫ C'.j) ≫ C'.p)
    [∀ x, ((lerayShriekAb σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A'))))).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ)
    (E : CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher (σ' ≫ C'.j) C'.p (2 * e) ≅
      CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙
        RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) 0 ⋙ RfShriek.higher C'.j C'.p (2 * e))
    (hE : E = (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A')))
      (σ' ≫ C'.j) C'.p C'.j C'.p σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) hC' hC' hι h₁ (e + 0) 0 ℓ hdc hS
      (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))))
      (constantLevelComplex_isLevel ℓ (Spec (.of (MvPolynomial (Fin e) B))))
      (fun x b => constantLevelShriek_isPrimary ℓ σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) x b))) :
    (smallEtalePullback σ).map (E.hom.app ν ≫
        (RfShriek.higher C'.j C'.p (2 * e)).map ((openCounitLevels ℓ σ').app ν) ≫
        (relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom.app ν) ≫
        (constIso σ ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ (σ' ≫ C'.j) C'.p C'σ.j C'σ.p hJ' hPσ (2 * e)).app ν ≫
        (relativeAffineSpaceTop ℓ hℓ B e C'σ hC'σ).hom.app ν := by
  have hbc : (smallEtalePullback σ).map ((relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom.app ν) ≫
      (constIso σ ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ C'.j C'.p C'σ.j C'σ.p hJσ hPσ (2 * e)).app ν ≫
        (relativeAffineSpaceTop ℓ hℓ B e C'σ hC'σ).hom.app ν := by
    exact rt_bc7 ℓ hℓ e χ σ hσ σ' hσ' C' hC' C'σ hC'σ hJσ hPσ ν
  have hk := WeilConjectures.Etale.lerayShriekCorner_openCounitLevels (Spec.map (CommRingCat.ofHom (algebraMap K A'))) σ' C'.j C'.p hC' hι h₁ ℓ e hdc hS ν
    E hE
  have hb : (smallEtalePullback σ).map ((higherDirectImage C'.p (2 * e)).map
        ((shriekCompIso σ' C'.j).hom.app ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))).obj ν) ≫
          (shriek C'.j).map ((openCounitConst σ').app ((CurveTr.Lseq ℓ).obj ν) :
            (shriek σ').obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))).obj ν) ⟶
              (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A')))).obj ν))) ≫
        (higherShriekBaseChangeLevels ℓ C'.j C'.p C'σ.j C'σ.p hJσ hPσ (2 * e)).app ν =
      (higherShriekBaseChangeLevels ℓ (σ' ≫ C'.j) C'.p C'σ.j C'σ.p hJ' hPσ (2 * e)).app ν := by
    rw [higherShriekBaseChangeLevels_app, higherShriekBaseChangeLevels_app, higherShriekBaseChange_app,
      higherShriekBaseChange_app]
    have nb : (smallEtalePullback σ).map ((higherDirectImage C'.p (2 * e)).map
          ((shriekCompIso σ' C'.j).hom.app ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))).obj ν) ≫
            (shriek C'.j).map ((openCounitConst σ').app ((CurveTr.Lseq ℓ).obj ν) :
            (shriek σ').obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))).obj ν) ⟶
              (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A')))).obj ν))) ≫
          higherDirectImageBaseChange hPσ (2 * e) ((shriek C'.j).obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A')))).obj ν)) =
        higherDirectImageBaseChange hPσ (2 * e) ((shriek (σ' ≫ C'.j)).obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))).obj ν)) ≫
          (higherDirectImage C'σ.p (2 * e)).map ((smallEtalePullback vσ).map
            ((shriekCompIso σ' C'.j).hom.app ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))).obj ν) ≫
              (shriek C'.j).map ((openCounitConst σ').app ((CurveTr.Lseq ℓ).obj ν) :
            (shriek σ').obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))).obj ν) ⟶
              (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A')))).obj ν))) :=
      (higherDirectImageBaseChangeNat hPσ (2 * e)).naturality _
    simp only [Category.assoc]
    rw [← Category.assoc ((smallEtalePullback σ).map _), nb, Category.assoc]
    congr 1
    have hs := congrArg (higherDirectImage C'σ.p (2 * e)).map
      (rt_sheaf_L σ' C'.j C'σ.j vσ hJσ hJ' (CurveTr.Lseq ℓ) ν)
    simp only [(higherDirectImage C'σ.p (2 * e)).map_comp] at hs
    simp only [RfShriek.higher, Functor.comp_map]
    exact hs
  rw [← Category.assoc (E.hom.app ν), hk, (smallEtalePullback σ).map_comp, Category.assoc, hbc,
    ← Category.assoc, hb]

end WeilConjectures.Etale
end

end

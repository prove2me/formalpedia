-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBinding_r1OneFormClass_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:06:55.845086+00:00
-- url     : https://prove2.me/submissions/998d66ef-4c93-486f-acbf-d016fb36568d

import Definitions.hex_1e.hex_4d.Def_HodgeComputerFPT_GlobalOneFormAPI
import Definitions.hex_b3.hex_7a.Def_HodgeComputerFPT_GysinBindP3_Public2

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap
open FptGysinClass FptGysinBindP3 FptGlobalOneForm

noncomputable section

private lemma secEquivCurveU1Top_r1SecEquiv_aux (r : R1) :
    secEquivCurveU1Top (r1SecEquiv r) = r := by
  have hImg : curveU1.ι ''ᵁ (⊤ : curveU1.toScheme.Opens) = curveU1 := by
    apply TopologicalSpace.Opens.ext; ext y; simp [Scheme.Opens.opensRange_ι]
  have hImg1 : curveU1Hom ''ᵁ (⊤ : (Spec (CommRingCat.of R1)).Opens) = curveU1 := by
    apply TopologicalSpace.Opens.ext; ext y; simp [curveU1, Scheme.Hom.opensRange]
  have hle1 : (⊤ : (Spec (CommRingCat.of R1)).Opens) ≤ curveU1Hom ⁻¹ᵁ curveU1 := by
    rw [← hImg1]; exact (curveU1Hom.preimage_image_eq ⊤).ge
  let φ : Sec sC curveU1 →+* R1 :=
    (curveU1Hom.appLE curveU1 ⊤ hle1 ≫ (Scheme.ΓSpecIso (CommRingCat.of R1)).hom).hom
  have hOpen_eq : ∀ y : Sec sC curveU1, secEquivCurveU1Open y = φ y := fun y => by
    rw [show secEquivCurveU1Open y = _ from
      GlueTwoAffineData.secEquivOfOpenImmersion_apply sC curveU1Hom
        (by
          have h0 : curveGlueData.ι false ≫ sC =
              Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
            curveOpenCover.ι_glueMorphisms _ _ false
          rw [curveU1Hom, Category.assoc, h0, ← Spec.map_comp]
          congr 1)
        rfl hImg1 y]
    change (curveC.presheaf.map (eqToHom hImg1).op ≫
        curveU1Hom.appLE (curveU1Hom ''ᵁ ⊤) ⊤ (curveU1Hom.preimage_image_eq ⊤).ge ≫
        (Scheme.ΓSpecIso (CommRingCat.of R1)).hom).hom y =
      (curveU1Hom.appLE curveU1 ⊤ hle1 ≫ (Scheme.ΓSpecIso (CommRingCat.of R1)).hom).hom y
    have hmap : curveC.presheaf.map (eqToHom hImg1).op ≫
        curveU1Hom.appLE (curveU1Hom ''ᵁ ⊤) ⊤ (curveU1Hom.preimage_image_eq ⊤).ge =
      curveU1Hom.appLE curveU1 ⊤ hle1 := by
      rw [Subsingleton.elim (eqToHom hImg1) (homOfLE hImg1.le)]
      exact Scheme.Hom.map_appLE curveU1Hom (curveU1Hom.preimage_image_eq ⊤).ge (homOfLE hImg1.le).op
    rw [← Category.assoc, hmap]
  have hTop_eq : ∀ y : Sec sC curveU1,
      secEquivCurveU1Top
        (KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤ (secRes sC (le_of_eq hImg) y)) =
      secEquivCurveU1Open y := fun y => by
    change secEquivCurveU1Open
      (((curveU1.ι.appIso ⊤).inv ≫ curveC.presheaf.map (eqToHom hImg.symm).op).hom
        ((curveU1.ι.appLE (curveU1.ι ''ᵁ ⊤) ⊤ (curveU1.ι.preimage_image_eq ⊤).ge).hom
          ((curveC.presheaf.map (homOfLE hImg.le).op).hom y))) = secEquivCurveU1Open y
    congr 1
    have hcomp : curveC.presheaf.map (homOfLE hImg.le).op ≫
        curveU1.ι.appLE (curveU1.ι ''ᵁ ⊤) ⊤ (curveU1.ι.preimage_image_eq ⊤).ge ≫
        (curveU1.ι.appIso ⊤).inv ≫ curveC.presheaf.map (eqToHom hImg.symm).op = 𝟙 _ := by
      rw [Scheme.Hom.appLE_appIso_inv_assoc, ← Functor.map_comp, ← Functor.map_comp,
        ← op_comp, ← op_comp]
      have hid : (eqToHom hImg.symm ≫ homOfLE (le_refl (curveU1.ι ''ᵁ ⊤))) ≫ homOfLE hImg.le =
          𝟙 curveU1 :=
        Subsingleton.elim _ _
      rw [hid, op_id, CategoryTheory.Functor.map_id]
    exact congrArg (fun ψ => ψ.hom y) hcomp
  have hphi_surj : Function.Surjective φ :=
    (Scheme.ΓSpecIso (CommRingCat.of R1)).commRingCatIsoToRingEquiv.surjective.comp
      (KunnethPullbackAux.bijective_appLE_of_eq curveU1Hom hImg1 hle1).2
  obtain ⟨y, hy⟩ := hphi_surj r
  have hr1 : r1SecEquiv r =
      KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤ (secRes sC (le_of_eq hImg) y) := by
    have heq_y : (r1SecEquiv.symm
        (KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤ (secRes sC (le_of_eq hImg) y))) = r := by
      rw [← hy]
      change φ ((secRes sC (le_of_eq hImg.symm))
        ((KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤).symm
          (KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤ (secRes sC (le_of_eq hImg) y)))) = φ y
      rw [AlgEquiv.symm_apply_apply]
      congr 1
      exact (AlgHom.congr_fun (secRes_comp sC (le_of_eq hImg.symm) (le_of_eq hImg)) y).trans
        (AlgHom.congr_fun (secRes_id sC _) y)
    exact (r1SecEquiv.symm.injective (by rw [AlgEquiv.symm_apply_apply]; exact heq_y.symm))
  rw [hr1, hTop_eq y, hOpen_eq y, hy]

private lemma secEquivCurveU1Top_symm_eq_r1SecEquiv_aux :
    secEquivCurveU1Top.symm = r1SecEquiv := by
  ext r
  apply secEquivCurveU1Top.injective
  rw [AlgEquiv.apply_symm_apply, secEquivCurveU1Top_r1SecEquiv_aux]

private lemma covCurveU1_eq_curveU1Cover1 : covCurveU1 = curveU1Cover1 := rfl

end

theorem solution : r1OneFormClass etaCoeffR1 ≠ 0 := by
  have hne := curveU1_pullback_etaCurveC_ne_zero ⟨curveCover2⟩ ⟨curveU1Cover1⟩
  obtain ⟨hcU1, heq⟩ := curveU1_pullback_etaCurveC_eq_etaR1 ⟨curveCover2⟩ ⟨curveU1Cover1⟩
  have hcov : covCurveU1 = curveU1Cover1 := covCurveU1_eq_curveU1Cover1
  have haux : ∀ (sep1 sep2 : curveU1.toScheme.IsSeparated)
      (hcov1 hcov2 : Nonempty (FinAffineCover curveU1.toScheme))
      (W1 W2 : FinAffineCover curveU1.toScheme) (hW : W1 = W2)
      (c1 : (cechDeRhamComplex (curveU1.ι ≫ sC) W1).obj 1)
      (hc1 : (cechDeRhamComplex (curveU1.ι ≫ sC) W1).d 1 c1 = 0)
      (c2 : (cechDeRhamComplex (curveU1.ι ≫ sC) W2).obj 1)
      (hc2 : (cechDeRhamComplex (curveU1.ι ≫ sC) W2).d 1 c2 = 0),
      (hW ▸ c1) = c2 →
      @H_dR_equiv K _ curveU1.toScheme sep1 (curveU1.ι ≫ sC) hcov1 W1 1
        ((cechDeRhamComplex (curveU1.ι ≫ sC) W1).mkH 1 c1 hc1) =
      @H_dR_equiv K _ curveU1.toScheme sep2 (curveU1.ι ≫ sC) hcov2 W2 1
        ((cechDeRhamComplex (curveU1.ι ≫ sC) W2).mkH 1 c2 hc2) := by
    intro sep1 sep2 hcov1 hcov2 W1 W2 hW c1 hc1 c2 hc2 hce
    subst hW
    have hsep : sep1 = sep2 := Subsingleton.elim _ _
    subst hsep
    have hcov_eq : hcov1 = hcov2 := Subsingleton.elim _ _
    subst hcov_eq
    subst hce
    rfl
  have hclass_eq :
      @H_dR_equiv K _ curveU1.toScheme
          ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
          (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ covCurveU1 1
          ((cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).mkH 1 _ hcU1) =
        r1OneFormClass etaCoeffR1 := by
    unfold r1OneFormClass
    apply haux _ _ _ _ covCurveU1 curveU1Cover1 hcov _ hcU1 (r1OneFormCocycle etaCoeffR1)
      (r1OneFormCocycle_closed etaCoeffR1)
    dsimp only [hcov]
    funext p q hpq
    cases p with
    | zero =>
      change (0 : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ 0 q) = _
      exact (r1OneFormCocycle_eq_zero_of_ne etaCoeffR1 hpq (by omega)).symm
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero =>
          funext α
          have hα : α = ![(0 : Fin 1)] := by
            funext m; fin_cases m
            exact Fin.ext (by have := (α 0).isLt; change (α 0).val = 0; dsimp [covCurveU1] at this; omega)
          subst hα
          unfold r1OneFormCocycle
          rw [dif_pos (⟨rfl, rfl⟩ : (1 : ℕ) = 1 ∧ (0 : ℕ) = 0)]
          dsimp only
          have h_eq : ∀ (U : curveU1.toScheme.Opens) (hU : U = ⊤) (hle : U ≤ ⊤),
              deRhamMap (((hU ▸ AlgEquiv.refl : Sec (curveU1.ι ≫ sC) U ≃ₐ[K]
                Sec (curveU1.ι ≫ sC) ⊤).trans secEquivCurveU1Top).symm.toAlgHom) 1
                (deRham1OfKaehler etaR1) =
              deRhamSecRes (curveU1.ι ≫ sC) hle 1 (r1OneFormSec etaCoeffR1) := by
            intro U hU hle
            subst hU
            rw [deRhamSecRes, secRes_id, deRhamMap_id, LinearMap.id_apply]
            apply Subtype.ext
            change deRhamAlgMap secEquivCurveU1Top.symm.toAlgHom
                (ExteriorAlgebra.ι R1 (etaCoeffR1 • KaehlerDifferential.D K R1 tParamR1)) =
              r1SecEquiv etaCoeffR1 •
                ExteriorAlgebra.ι (Sec (curveU1.ι ≫ sC) ⊤)
                  (KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv tParamR1))
            rw [secEquivCurveU1Top_symm_eq_r1SecEquiv_aux, deRhamAlgMap_ι, kaehlerMap_smul,
              kaehlerMap_D, LinearMap.map_smul]
            rfl
          exact h_eq _ _ (opensInter_le curveU1Cover1.open_ (![(0 : Fin 1)]) 0)
        | succ q' =>
          change (0 : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ 1 (q' + 1)) = _
          exact (r1OneFormCocycle_eq_zero_of_ne etaCoeffR1 hpq (by omega)).symm
      | succ p'' =>
        change (0 : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ (p'' + 2) q) = _
        exact (r1OneFormCocycle_eq_zero_of_ne etaCoeffR1 hpq (by omega)).symm
  intro h0
  exact hne (heq.trans (hclass_eq.trans h0))

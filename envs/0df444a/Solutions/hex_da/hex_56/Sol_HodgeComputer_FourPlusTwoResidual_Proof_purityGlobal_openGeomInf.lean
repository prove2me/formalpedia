-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_openGeomInf
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:46:08.409252+00:00
-- url     : https://prove2.me/submissions/b6a19651-3669-43a6-ad85-8c379bc40305

import Definitions.hex_3e.hex_30.Def_HodgeComputerFPT_PurityGlobal_CurveCharts
import Definitions.hex_73.hex_6d.Def_HodgeComputerFPT_PurityGlobal_CurveAlg

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

/-! ### 2.2: Chart Intersections `D_+(P) ∩ D_+(x_k)` on `T_K` and `curveU1 ⊆ curveOpen true` -/

private lemma eval₂_tkCoordAlg_eq_away_mk {d : ℕ} (k : Fin 4) (P : MvPolynomial (Fin 4) K)
    (hP : P.IsHomogeneous d) :
    MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P =
      HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) d
        (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
        (by simpa [ofBaseGraded] using ofBaseGraded.map_mem hP) := by
  apply HomogeneousLocalization.val_injective
  change (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P).val =
    Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
      (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
        Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
        Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)))
  rw [P.as_sum, map_sum, MvPolynomial.eval₂_sum]
  have hterm : ∀ m ∈ P.support,
      (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
          (MvPolynomial.monomial m (P.coeff m))).val =
        Localization.mk
          (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
          (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
            Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
    intro m hm
    have hdeg : ∑ i : Fin 4, m i = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      rw [← hw]
      exact (Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi)).symm
    rw [MvPolynomial.eval₂_monomial, HomogeneousLocalization.val_mul]
    have hc : (algebraMap K (TKChartRing k) (P.coeff m)).val =
        Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C (P.coeff m))) 1 :=
      rfl
    have hprod : (m.prod fun i e => tkCoordAlg k i ^ e).val =
        Localization.mk
          (CyclicGradRing.ofBase (H := FptSymbols.genericH) (m.prod fun i e => (MvPolynomial.X i) ^ e))
          (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
            Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
      rw [Finsupp.prod, Finsupp.prod, map_prod]
      have hstep : ∀ s : Finset (Fin 4),
          (∏ i ∈ s, tkCoordAlg k i ^ m i).val =
            Localization.mk
              (CyclicGradRing.ofBase (H := FptSymbols.genericH) (∏ i ∈ s, (MvPolynomial.X i) ^ m i))
              (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ (∑ i ∈ s, m i),
                Submonoid.pow_mem _ (Submonoid.mem_powers _) (∑ i ∈ s, m i)⟩ :
                Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi, HomogeneousLocalization.val_mul, ih,
            Finset.prod_insert hi, Finset.sum_insert hi, map_mul]
          have hpow : (tkCoordAlg k i ^ m i).val =
              Localization.mk
                (CyclicGradRing.ofBase (H := FptSymbols.genericH) ((MvPolynomial.X i) ^ m i))
                (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ m i,
                  Submonoid.pow_mem _ (Submonoid.mem_powers _) (m i)⟩ :
                  Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
            rw [HomogeneousLocalization.val_pow, tkCoordAlg, HomogeneousLocalization.Away.mk,
              HomogeneousLocalization.val_mk, Localization.mk_pow, map_pow]
            congr 1; apply Subtype.ext; simp [pow_one]
          rw [hpow, Localization.mk_mul]
          congr 1; apply Subtype.ext; exact (pow_add _ _ _).symm
      have hsup := hstep m.support
      have hsum_eq : ∑ i ∈ m.support, m i = d := by
        rw [← hdeg]
        exact Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
          Finsupp.notMem_support_iff.mp hi)
      rw [hsum_eq] at hsup
      simpa only [map_prod] using hsup
    rw [hc, hprod, Localization.mk_mul, one_mul, ← map_mul, MvPolynomial.monomial_eq]
  have hsum_val : ∀ (s : Finset (Fin 4 →₀ ℕ)) (g : (Fin 4 →₀ ℕ) → TKChartRing k),
      (∑ m ∈ s, g m).val = ∑ m ∈ s, (g m).val := fun s g => by
    induction s using Finset.induction_on with
    | empty => simp [HomogeneousLocalization.val_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
  rw [hsum_val]
  calc ∑ m ∈ P.support, (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
          (MvPolynomial.monomial m (P.coeff m))).val
      = ∑ m ∈ P.support, Localization.mk
          (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
          (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
            Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) :=
        Finset.sum_congr rfl hterm
    _ = Localization.mk
          (∑ m ∈ P.support, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
          (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
            Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
        clear hterm hP
        induction P.support using Finset.induction_on with
        | empty => simp [Localization.mk_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]

/-- On the standard chart `tkOpen4 k = D_+(x_k)`, intersecting `D_+(ofBase P)` (for a positive-degree
homogeneous polynomial `P ∈ K[x₀,x₁,x₂,x₃]`) with `tkOpen4 k` equals the scheme `basicOpen` of its
dehomogenization `eval₂ _ (tkCoordAlg k) P`. -/
lemma basicOpen_ofBase_inf_tkOpen4 {d : ℕ} (hd : 0 < d) (k : Fin 4)
    (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d) :
    Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) P) ⊓ tkOpen4 k =
      T_K.basicOpen (secToΓ sTK (tkOpen4 k)
        (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P))) := by
  let ιk := Proj.awayι TKGrad
    (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrange : ιk.opensRange = tkOpen4 k :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hP_grad : CyclicGradRing.ofBase (H := FptSymbols.genericH) P ∈ TKGrad d := by
    refine ⟨hP, ?_, ?_⟩
    · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]
    · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]
  have hpre_eq :
      ιk ⁻¹ᵁ (Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) P) ⊓ tkOpen4 k) =
      ιk ⁻¹ᵁ (T_K.basicOpen (secToΓ sTK (tkOpen4 k)
        (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)))) := by
    have hpre_tk : ιk ⁻¹ᵁ tkOpen4 k = ⊤ := by
      rw [← hrange]; exact ιk.preimage_opensRange
    have hL : ιk ⁻¹ᵁ (Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) P) ⊓ tkOpen4 k) =
        PrimeSpectrum.basicOpen
          (HomogeneousLocalization.Away.isLocalizationElem (ofBase_X_mem_TKGrad k) hP_grad) := by
      change (ιk ⁻¹ᵁ Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)) ⊓
          (ιk ⁻¹ᵁ tkOpen4 k) = _
      rw [hpre_tk, inf_top_eq]
      exact Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad k) Nat.zero_lt_one hP_grad hd
    have hle : (⊤ : (Spec (CommRingCat.of (TKChartRing k))).Opens) ≤ ιk ⁻¹ᵁ tkOpen4 k :=
      hpre_tk.ge
    have hR : ιk ⁻¹ᵁ (T_K.basicOpen (secToΓ sTK (tkOpen4 k)
          (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)))) =
        PrimeSpectrum.basicOpen (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P) := by
      have h1 := Scheme.basicOpen_appLE ιk ⊤ (tkOpen4 k) hle
        (secToΓ sTK (tkOpen4 k)
          (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)))
      rw [top_inf_eq, basicOpen_eq_of_affine'] at h1
      rw [← h1]
      congr 1
      exact (tkChartSecEquiv k).symm_apply_apply
        (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)
    rw [hL, hR]
    congr 1
    rw [eval₂_tkCoordAlg_eq_away_mk k P hP]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.val_mk, pow_one]
  have h1 := congrArg (ιk ''ᵁ ·) hpre_eq
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
    hrange, inf_eq_right.mpr inf_le_right, inf_eq_right.mpr (T_K.basicOpen_le _)] at h1
  exact h1

private lemma isUnit_algebraMap_O0Ring_R1_tO0_pg : IsUnit (algebraMap O0Ring R1 tO0) := by
  obtain ⟨a, ha⟩ := sOpen_div_tParam
  have hs_eq : sOpen = a * tO0 := by
    apply o0_algebraMap_injective
    rw [map_mul, algebraMap_tO0, ha]
  have hu : IsUnit (algebraMap O0Ring R1 sOpen) :=
    IsLocalization.Away.algebraMap_isUnit (S := R1) sOpen
  rw [hs_eq, map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

private def o0AwayTToR1_pg : O0AwayT →ₐ[K] R1 where
  __ := IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1) isUnit_algebraMap_O0Ring_R1_tO0_pg
  commutes' c := by
    change IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1) isUnit_algebraMap_O0Ring_R1_tO0_pg
      (algebraMap O0Ring O0AwayT (algebraMap K O0Ring c)) = algebraMap K R1 c
    rw [IsLocalization.Away.lift_eq]; rfl

private lemma o0AwayTToR1_pg_comp_oInf :
    o0AwayTToR1_pg.comp (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) =
      oInfToR1 := by
  have hrL : r1ToLGamma.comp o0AwayTToR1_pg.toRingHom = o0AwayTToLGamma := by
    apply IsLocalization.ringHom_ext (Submonoid.powers tO0)
    ext a
    change r1ToLGamma (IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1)
      isUnit_algebraMap_O0Ring_R1_tO0_pg (algebraMap O0Ring O0AwayT a)) =
      o0AwayTToLGamma (algebraMap O0Ring O0AwayT a)
    rw [IsLocalization.Away.lift_eq, r1ToLGamma_algebraMap, o0AwayTToLGamma_alg]
  ext b
  apply r1ToLGamma_injective
  rw [r1ToLGamma_oInfToR1]
  change r1ToLGamma (o0AwayTToR1_pg (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b))) = _
  have h1 : r1ToLGamma (o0AwayTToR1_pg (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b))) =
      o0AwayTToLGamma (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b)) :=
    congrArg (fun f : O0AwayT →+* LGamma => f _) hrL
  rw [h1]
  apply lGammaEquivInf.injective
  rw [lGammaEquivInf.apply_symm_apply, ← oInfAwayTToLGammaInf_overlapHom]
  have hinv : overlapHom (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b)) =
      algebraMap OInfRing OInfAwayT b := overlapEquiv.apply_symm_apply _
  rw [hinv, oInfAwayTToLGammaInf_alg]

private lemma curveU1Hom_eq_oInfToR1 :
    curveU1Hom = Spec.map (CommRingCat.ofHom oInfToR1.toRingHom) ≫ curveGlueData.ι true := by
  have hfact : algebraMap O0Ring R1 = o0AwayTToR1_pg.toRingHom.comp (algebraMap O0Ring O0AwayT) :=
    RingHom.ext fun a => by
      change algebraMap O0Ring R1 a =
        IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1)
          isUnit_algebraMap_O0Ring_R1_tO0_pg (algebraMap O0Ring O0AwayT a)
      exact (IsLocalization.Away.lift_eq tO0 isUnit_algebraMap_O0Ring_R1_tO0_pg a).symm
  calc curveU1Hom
      = Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1)) ≫ curveGlueData.ι false := rfl
    _ = Spec.map (CommRingCat.ofHom o0AwayTToR1_pg.toRingHom) ≫ overlapToC := by
        rw [hfact, overlapToC, ← Category.assoc, ← Spec.map_comp]; rfl
    _ = Spec.map (CommRingCat.ofHom oInfToR1.toRingHom) ≫ curveGlueData.ι true := by
        rw [overlapToC_eq_true, ← Category.assoc, ← Spec.map_comp]
        exact congrArg (· ≫ curveGlueData.ι true)
          (congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom o0AwayTToR1_pg_comp_oInf)))

private lemma curveU1_le_curveOpen_true : curveU1 ≤ curveOpen true := by
  rintro x ⟨z, rfl⟩
  change curveU1Hom z ∈ Set.range (curveGlueData.ι true)
  rw [curveU1Hom_eq_oInfToR1]
  exact ⟨Spec.map (CommRingCat.ofHom oInfToR1.toRingHom) z, rfl⟩

private lemma secRes_oInf_to_u1 (b : OInfRing) :
    secRes sC curveU1_le_curveOpen_true (oInfSecEquiv b) = r1CurveSecEquiv (oInfToR1 b) :=
  secRes_specOpenSecEquiv (curveGlueData.ι true) curveGlueData_ι_true_sC (curveOpen true) rfl
    curveU1Hom curveU1Hom_sC curveU1 rfl curveU1_le_curveOpen_true oInfToR1
    curveU1Hom_eq_oInfToR1.symm b

/-! ### 2.4: Restriction Compatibility `U1_x_TK_open.ι ⁻¹ᵁ W_Z'_open = WM'_open` -/

private lemma preimage_rect0_eq (k : Fin 4) : U1_x_TK_open.ι ⁻¹ᵁ rect0 k = rectOpen k := by
  apply Opens.ext; ext x
  rw [rectOpen_eq_preimage k]
  change (prodDataCxTK.π₁ (U1_x_TK_open.ι x) ∈ curveOpen false ∧
      prodDataCxTK.π₂ (U1_x_TK_open.ι x) ∈ tkOpen4 k) ↔
    prodDataU1xTK.π₂ x ∈ tkOpen4 k
  have hx1 : prodDataCxTK.π₁ (U1_x_TK_open.ι x) ∈ curveOpen false :=
    curveU1_le_curveOpen_false x.2
  simp only [hx1, true_and]
  rfl

private lemma preimage_rectInf_eq (k : Fin 4) : U1_x_TK_open.ι ⁻¹ᵁ rectInf k = rectOpen k := by
  apply Opens.ext; ext x
  rw [rectOpen_eq_preimage k]
  change (prodDataCxTK.π₁ (U1_x_TK_open.ι x) ∈ curveOpen true ∧
      prodDataCxTK.π₂ (U1_x_TK_open.ι x) ∈ tkOpen4 k) ↔
    prodDataU1xTK.π₂ x ∈ tkOpen4 k
  have hx1 : prodDataCxTK.π₁ (U1_x_TK_open.ι x) ∈ curveOpen true :=
    curveU1_le_curveOpen_true x.2
  simp only [hx1, true_and]
  rfl

private lemma secPullback_fromO0 (k : Fin 4) (a : O0Ring) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)
        (fromO0 k a) =
      fromR1 k (algebraMap O0Ring R1 a) := by
  have hle_fst : rect0 k ≤ prodDataCxTK.π₁ ⁻¹ᵁ curveOpen false := prodRect_le_fst _ _ _ _
  have hle_comp : rectOpen k ≤ (U1_x_TK_open.ι ≫ prodDataCxTK.π₁) ⁻¹ᵁ curveOpen false :=
    (le_of_eq (preimage_rect0_eq k).symm).trans (U1_x_TK_open.ι.preimage_mono hle_fst)
  have h1 : (prodDataCxTK.π₁.appLE (curveOpen false) (rect0 k) hle_fst ≫
      U1_x_TK_open.ι.appLE (rect0 k) (rectOpen k) (le_of_eq (preimage_rect0_eq k).symm)).hom
        (o0SecEquiv a) =
      ((U1_x_TK_open.ι ≫ prodDataCxTK.π₁).appLE (curveOpen false) (rectOpen k) hle_comp).hom
        (o0SecEquiv a) :=
    congrArg (fun m => m.hom (o0SecEquiv a))
      (Scheme.Hom.appLE_comp_appLE U1_x_TK_open.ι prodDataCxTK.π₁ (curveOpen false) (rect0 k) (rectOpen k)
        hle_fst (le_of_eq (preimage_rect0_eq k).symm))
  have hmor : U1_x_TK_open.ι ≫ prodDataCxTK.π₁ = prodDataU1xTK.π₁ ≫ curveU1.ι :=
    (prodDataCxTK.restrictLeft_π₁_ι curveU1).symm
  have hle_u : (⊤ : curveU1.toScheme.Opens) ≤ curveU1.ι ⁻¹ᵁ curveOpen false :=
    top_le_preimage_curveU1.trans (curveU1.ι.preimage_mono curveU1_le_curveOpen_false)
  have hle_comp2 : rectOpen k ≤ (prodDataU1xTK.π₁ ≫ curveU1.ι) ⁻¹ᵁ curveOpen false := by
    rw [← hmor]; exact hle_comp
  have h2 : ((U1_x_TK_open.ι ≫ prodDataCxTK.π₁).appLE (curveOpen false) (rectOpen k) hle_comp).hom
        (o0SecEquiv a) =
      ((prodDataU1xTK.π₁ ≫ curveU1.ι).appLE (curveOpen false) (rectOpen k) hle_comp2).hom
        (o0SecEquiv a) :=
    congrArg (fun m => m.hom (o0SecEquiv a)) (KunnethPullbackAux.appLE_eq_of_eq hmor _ _ hle_comp)
  have hle_r : rectOpen k ≤ prodDataU1xTK.π₁ ⁻¹ᵁ ⊤ := prodRect_le_fst _ _ _ _
  have h3 : ((prodDataU1xTK.π₁ ≫ curveU1.ι).appLE (curveOpen false) (rectOpen k) hle_comp2).hom
        (o0SecEquiv a) =
      (prodDataU1xTK.π₁.appLE ⊤ (rectOpen k) hle_r).hom
        ((curveU1.ι.appLE (curveOpen false) ⊤ hle_u).hom (o0SecEquiv a)) :=
    (congrArg (fun m => m.hom (o0SecEquiv a))
      (Scheme.Hom.appLE_comp_appLE prodDataU1xTK.π₁ curveU1.ι (curveOpen false) ⊤ (rectOpen k) hle_u hle_r)).symm
  have h4 : (curveU1.ι.appLE (curveOpen false) ⊤ hle_u).hom (o0SecEquiv a) =
      r1SecEquiv (algebraMap O0Ring R1 a) := by
    have hmap : curveU1.ι.appLE (curveOpen false) ⊤ hle_u =
        curveC.presheaf.map (homOfLE curveU1_le_curveOpen_false).op ≫
          curveU1.ι.appLE curveU1 ⊤ top_le_preimage_curveU1 :=
      (Scheme.Hom.map_appLE curveU1.ι top_le_preimage_curveU1 (homOfLE curveU1_le_curveOpen_false).op).symm
    rw [hmap]
    change secPullback (f := curveU1.ι) (sY := sC) rfl top_le_preimage_curveU1
        (secRes sC curveU1_le_curveOpen_false (o0SecEquiv a)) = _
    rw [secRes_o0_to_u1, r1SecEquiv_eq_pullback]
  exact h1.trans (h2.trans (h3.trans (congrArg _ h4)))

private lemma secPullback_fromOInf (k : Fin 4) (b : OInfRing) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)
        (fromOInf k b) =
      fromR1 k (oInfToR1 b) := by
  have hle_fst : rectInf k ≤ prodDataCxTK.π₁ ⁻¹ᵁ curveOpen true := prodRect_le_fst _ _ _ _
  have hle_comp : rectOpen k ≤ (U1_x_TK_open.ι ≫ prodDataCxTK.π₁) ⁻¹ᵁ curveOpen true :=
    (le_of_eq (preimage_rectInf_eq k).symm).trans (U1_x_TK_open.ι.preimage_mono hle_fst)
  have h1 : (prodDataCxTK.π₁.appLE (curveOpen true) (rectInf k) hle_fst ≫
      U1_x_TK_open.ι.appLE (rectInf k) (rectOpen k) (le_of_eq (preimage_rectInf_eq k).symm)).hom
        (oInfSecEquiv b) =
      ((U1_x_TK_open.ι ≫ prodDataCxTK.π₁).appLE (curveOpen true) (rectOpen k) hle_comp).hom
        (oInfSecEquiv b) :=
    congrArg (fun m => m.hom (oInfSecEquiv b))
      (Scheme.Hom.appLE_comp_appLE U1_x_TK_open.ι prodDataCxTK.π₁ (curveOpen true) (rectInf k) (rectOpen k)
        hle_fst (le_of_eq (preimage_rectInf_eq k).symm))
  have hmor : U1_x_TK_open.ι ≫ prodDataCxTK.π₁ = prodDataU1xTK.π₁ ≫ curveU1.ι :=
    (prodDataCxTK.restrictLeft_π₁_ι curveU1).symm
  have hle_u : (⊤ : curveU1.toScheme.Opens) ≤ curveU1.ι ⁻¹ᵁ curveOpen true :=
    top_le_preimage_curveU1.trans (curveU1.ι.preimage_mono curveU1_le_curveOpen_true)
  have hle_comp2 : rectOpen k ≤ (prodDataU1xTK.π₁ ≫ curveU1.ι) ⁻¹ᵁ curveOpen true := by
    rw [← hmor]; exact hle_comp
  have h2 : ((U1_x_TK_open.ι ≫ prodDataCxTK.π₁).appLE (curveOpen true) (rectOpen k) hle_comp).hom
        (oInfSecEquiv b) =
      ((prodDataU1xTK.π₁ ≫ curveU1.ι).appLE (curveOpen true) (rectOpen k) hle_comp2).hom
        (oInfSecEquiv b) :=
    congrArg (fun m => m.hom (oInfSecEquiv b)) (KunnethPullbackAux.appLE_eq_of_eq hmor _ _ hle_comp)
  have hle_r : rectOpen k ≤ prodDataU1xTK.π₁ ⁻¹ᵁ ⊤ := prodRect_le_fst _ _ _ _
  have h3 : ((prodDataU1xTK.π₁ ≫ curveU1.ι).appLE (curveOpen true) (rectOpen k) hle_comp2).hom
        (oInfSecEquiv b) =
      (prodDataU1xTK.π₁.appLE ⊤ (rectOpen k) hle_r).hom
        ((curveU1.ι.appLE (curveOpen true) ⊤ hle_u).hom (oInfSecEquiv b)) :=
    (congrArg (fun m => m.hom (oInfSecEquiv b))
      (Scheme.Hom.appLE_comp_appLE prodDataU1xTK.π₁ curveU1.ι (curveOpen true) ⊤ (rectOpen k) hle_u hle_r)).symm
  have h4 : (curveU1.ι.appLE (curveOpen true) ⊤ hle_u).hom (oInfSecEquiv b) =
      r1SecEquiv (oInfToR1 b) := by
    have hmap : curveU1.ι.appLE (curveOpen true) ⊤ hle_u =
        curveC.presheaf.map (homOfLE curveU1_le_curveOpen_true).op ≫
          curveU1.ι.appLE curveU1 ⊤ top_le_preimage_curveU1 :=
      (Scheme.Hom.map_appLE curveU1.ι top_le_preimage_curveU1 (homOfLE curveU1_le_curveOpen_true).op).symm
    rw [hmap]
    change secPullback (f := curveU1.ι) (sY := sC) rfl top_le_preimage_curveU1
        (secRes sC curveU1_le_curveOpen_true (oInfSecEquiv b)) = _
    rw [secRes_oInf_to_u1, r1SecEquiv_eq_pullback]
  exact h1.trans (h2.trans (h3.trans (congrArg _ h4)))

private lemma secPullback_fromTK0 (k : Fin 4) (z : TKChartRing k) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)
        (fromTK0 k z) =
      fromTK k z := by
  have hle_snd : rect0 k ≤ prodDataCxTK.π₂ ⁻¹ᵁ tkOpen4 k := prodRect_le_snd _ _ _ _
  exact congrArg (fun m => m.hom (tkChartSecEquiv k z))
    (Scheme.Hom.appLE_comp_appLE U1_x_TK_open.ι prodDataCxTK.π₂ (tkOpen4 k) (rect0 k) (rectOpen k)
      hle_snd (le_of_eq (preimage_rect0_eq k).symm))

private lemma secPullback_fromTKInf (k : Fin 4) (z : TKChartRing k) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)
        (fromTKInf k z) =
      fromTK k z := by
  have hle_snd : rectInf k ≤ prodDataCxTK.π₂ ⁻¹ᵁ tkOpen4 k := prodRect_le_snd _ _ _ _
  exact congrArg (fun m => m.hom (tkChartSecEquiv k z))
    (Scheme.Hom.appLE_comp_appLE U1_x_TK_open.ι prodDataCxTK.π₂ (tkOpen4 k) (rectInf k) (rectOpen k)
      hle_snd (le_of_eq (preimage_rectInf_eq k).symm))

private lemma secPullback_dehom0 (k : Fin 4) (P : MvPolynomial (Fin 4) O0Ring) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)
        (dehom0 k P) =
      dehom k (MvPolynomial.map (algebraMap O0Ring R1) P) := by
  rw [dehom0, dehom, MvPolynomial.eval₂Hom_map_hom]
  change (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)).toRingHom
      (MvPolynomial.eval₂ (fromO0 k).toRingHom (coord0 k) P) = _
  rw [MvPolynomial.hom_eval₂]
  have hf : (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)).toRingHom.comp
        (fromO0 k).toRingHom =
      (fromR1 k).toRingHom.comp (algebraMap O0Ring R1) :=
    RingHom.ext fun a => secPullback_fromO0 k a
  have hg : (fun j => (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rect0_eq k).symm)).toRingHom
        (coord0 k j)) = coordRect k :=
    funext fun j => secPullback_fromTK0 k (tkCoordAlg k j)
  rw [hf, hg]
  rfl

private lemma secPullback_dehomInf (k : Fin 4) (P : MvPolynomial (Fin 4) OInfRing) :
    secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)
        (dehomInf k P) =
      dehom k (MvPolynomial.map oInfToR1.toRingHom P) := by
  rw [dehomInf, dehom, MvPolynomial.eval₂Hom_map_hom]
  change (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)).toRingHom
      (MvPolynomial.eval₂ (fromOInf k).toRingHom (coordInf k) P) = _
  rw [MvPolynomial.hom_eval₂]
  have hf : (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)).toRingHom.comp
        (fromOInf k).toRingHom =
      (fromR1 k).toRingHom.comp oInfToR1.toRingHom :=
    RingHom.ext fun b => secPullback_fromOInf k b
  have hg : (fun j => (secPullback (f := U1_x_TK_open.ι) (sY := sCxTK) rfl (le_of_eq (preimage_rectInf_eq k).symm)).toRingHom
        (coordInf k j)) = coordRect k :=
    funext fun j => secPullback_fromTKInf k (tkCoordAlg k j)
  rw [hf, hg]
  rfl

/-- Pulling `W_Z'_open` back to `U₁ ×_K T_K` recovers `WM'_open` identically! -/
theorem W_Z'_open_inf_U1 : U1_x_TK_open.ι ⁻¹ᵁ W_Z'_open = WM'_open := by
  apply le_antisymm
  · -- `≤`: check each of the 4 pieces of `W_Z'_raw` pulls back into `WM'_open`.
    have hle_raw : U1_x_TK_open.ι ⁻¹ᵁ W_Z'_open ≤ U1_x_TK_open.ι ⁻¹ᵁ W_Z'_raw :=
      U1_x_TK_open.ι.preimage_mono inf_le_left
    refine hle_raw.trans ?_
    change (U1_x_TK_open.ι ⁻¹ᵁ (U1_x_TK_open.ι ''ᵁ WM'_open)) ⊔
        (U1_x_TK_open.ι ⁻¹ᵁ (prodDataCxTK.π₂ ⁻¹ᵁ A0_open)) ⊔
        (U1_x_TK_open.ι ⁻¹ᵁ (⨆ ik : Fin n0 × Fin 4, openTildeG0 ik.1 ik.2)) ⊔
        (U1_x_TK_open.ι ⁻¹ᵁ (⨆ jk : Fin nInf × Fin 4, openTildeGInf jk.1 jk.2)) ≤ WM'_open
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · rw [U1_x_TK_open.ι.preimage_image_eq]
    · -- Piece 2: `U1_x_TK_open.ι ⁻¹ᵁ (π₂ ⁻¹ᵁ A0_open) ≤ WM'_open` via `F_Z_mem_ideal_R1`!
      intro x hx
      have hx_cov : x ∈ ⨆ k : Fin 4, rectOpen k := by rw [iSup_rectOpen_eq_top]; trivial
      obtain ⟨k, hxk⟩ := Opens.mem_iSup.mp hx_cov
      have hA0_le_FZ : A0_open ≤ Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) F_Z) := by
        rw [A0_open, A_0, map_mul, Proj.basicOpen_mul]
        exact inf_le_right
      have hx_tk : prodDataU1xTK.π₂ x ∈
          Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) F_Z) ⊓ tkOpen4 k :=
        ⟨hA0_le_FZ hx, by rw [rectOpen_eq_preimage k] at hxk; exact hxk⟩
      rw [basicOpen_ofBase_inf_tkOpen4 F_Z_deg_pos k F_Z F_Z_isHomogeneous] at hx_tk
      have hx_bas : x ∈ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k)
          (fromTK k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) F_Z))) := by
        have happ := Scheme.basicOpen_appLE prodDataU1xTK.π₂ (rectOpen k) (tkOpen4 k)
          (prodRect_le_snd _ _ _ _)
          (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) F_Z)))
        change x ∈ U1_x_TK.basicOpen (prodDataU1xTK.π₂.appLE (tkOpen4 k) (rectOpen k) (prodRect_le_snd _ _ _ _)
          (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) F_Z))))
        rw [happ]
        exact ⟨hxk, hx_tk⟩
      rw [← dehom_map_K k F_Z] at hx_bas
      obtain ⟨A, B, _, _, hAB⟩ := F_Z_mem_ideal_R1
      have hmem : MvPolynomial.map (algebraMap K R1) F_Z ∈
          Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1)) :=
        Ideal.mem_span_pair.mpr ⟨A, B, hAB.symm⟩
      exact basicOpen_dehom_le_WM'_of_mem_ideal k _ hmem hx_bas
    · -- Piece 3: `openTildeG0 i k` pulls back to `basicOpen (dehom k (map _ (tildeG0 i))) ≤ WM'_open`!
      intro x hx
      obtain ⟨⟨i, k⟩, hxik⟩ := Opens.mem_iSup.mp hx
      have hxk : x ∈ rectOpen k := by
        rw [← preimage_rect0_eq k]
        exact C_x_TK.basicOpen_le _ hxik
      have hbas : U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k)
            (dehom k (MvPolynomial.map (algebraMap O0Ring R1) (tildeG0 i)))) =
          rectOpen k ⊓ U1_x_TK_open.ι ⁻¹ᵁ openTildeG0 i k := by
        rw [← secPullback_dehom0 k (tildeG0 i)]
        exact Scheme.basicOpen_appLE U1_x_TK_open.ι (rectOpen k) (rect0 k)
          (le_of_eq (preimage_rect0_eq k).symm) _
      have hx_bas : x ∈ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k)
          (dehom k (MvPolynomial.map (algebraMap O0Ring R1) (tildeG0 i)))) := by
        rw [hbas]; exact ⟨hxk, hxik⟩
      exact basicOpen_dehom_le_WM'_of_mem_ideal k _ (tildeG0_mem_ideal_R1 i) hx_bas
    · -- Piece 4: `openTildeGInf j k` pulls back to `basicOpen (dehom k (map oInfToR1 (tildeGInf j))) ≤ WM'_open`!
      intro x hx
      obtain ⟨⟨j, k⟩, hxjk⟩ := Opens.mem_iSup.mp hx
      have hxk : x ∈ rectOpen k := by
        rw [← preimage_rectInf_eq k]
        exact C_x_TK.basicOpen_le _ hxjk
      have hbas : U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k)
            (dehom k (MvPolynomial.map oInfToR1.toRingHom (tildeGInf j)))) =
          rectOpen k ⊓ U1_x_TK_open.ι ⁻¹ᵁ openTildeGInf j k := by
        rw [← secPullback_dehomInf k (tildeGInf j)]
        exact Scheme.basicOpen_appLE U1_x_TK_open.ι (rectOpen k) (rectInf k)
          (le_of_eq (preimage_rectInf_eq k).symm) _
      have hx_bas : x ∈ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k)
          (dehom k (MvPolynomial.map oInfToR1.toRingHom (tildeGInf j)))) := by
        rw [hbas]; exact ⟨hxk, hxjk⟩
      exact basicOpen_dehom_le_WM'_of_mem_ideal k _ (tildeGInf_mem_ideal_R1 j) hx_bas
  · -- `≥`: `U1_x_TK_open.ι ''ᵁ WM'_open ≤ W_Z'_raw` and `≤ U1_x_TK_open ≤ Y'_open`.
    intro x hx
    exact ⟨Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)), Or.inl x.2⟩

end FptPurityGlobal

end

theorem solution : FptPurityGlobal.PurityGlobalOpenGeomInfBundle where
  basicOpen_ofBase_inf_tkOpen4 := FptPurityGlobal.basicOpen_ofBase_inf_tkOpen4
  W_Z'_open_inf_U1 := FptPurityGlobal.W_Z'_open_inf_U1

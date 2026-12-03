-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:36:03.506613+00:00
-- url     : https://prove2.me/submissions/8a4efeb8-3446-4c16-a725-b40fd969462d

import Definitions.hex_24.hex_da.Def_HodgeComputerFPT_GysinBindChart_Core
import Theorems.hex_c2.hex_b9.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_omega
import Theorems.hex_df.hex_37.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_trans

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptGysinBindAlg

namespace FptGysinBindChart

private lemma sum_cRect_mul_GRect (k : Fin 4) :
    ∑ j : Fin 4, cRect k j * GRect k j.castSucc = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.sum_cRect_mul_GRect k
private lemma vol4EVal_rect_eq_zero (k : Fin 4) :
    vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.vol4EVal_rect_eq_zero k
private lemma vol4RVal_rect_eq_zero (k : Fin 4) (r : Fin 5) :
    vol4RVal (K := K) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.vol4RVal_rect_eq_zero k r
private lemma omegaTK3Rect_val (k : Fin 4) :
    (omegaTK3Rect k).1 =
      ∑ j : Fin 4, cRect k j •
        phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) j.castSucc :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.omegaTK3Rect_val k
private lemma GRect_smul_omegaTK3Rect (k : Fin 4) (r : Fin 5) :
    GRect k r • (omegaTK3Rect k).1 =
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.GRect_smul_omegaTK3Rect k r
private lemma totDiff_omegaTK3Rect_eq_zero (k : Fin 4) :
    deRhamTotalDiff K (Sec sU1xTK (rectOpen k)) (omegaTK3Rect k).1 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.totDiff_omegaTK3Rect_eq_zero k
private lemma deRhamAlgMap_smul.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap φ (a • x) = φ a • deRhamAlgMap φ x :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_smul φ a x
private lemma deRhamAlgMap_phiFormVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    deRhamAlgMap φ (phiFormVal (K := K) v ω r) =
      phiFormVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_phiFormVal φ v ω r
private lemma deRhamAlgMap_vol4EVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    deRhamAlgMap φ (vol4EVal (K := K) v ω) =
      vol4EVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_vol4EVal φ v ω
private lemma deRhamAlgMap_vol4RVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    deRhamAlgMap φ (vol4RVal (K := K) ω r) =
      vol4RVal (K := K) (fun s => kaehlerMap φ (ω s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_vol4RVal φ ω r

private def mkRectTransData (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) : RectTransData k ℓ hk hℓ where
  L := rectTransUnit k ℓ hk hℓ
  coord_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.coord_eq k ℓ hk hℓ
  u_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.u_eq k ℓ hk hℓ
  dehom_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.dehom_eq k ℓ hk hℓ
  t_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.t_eq k ℓ hk hℓ
  z5_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.z5_eq k ℓ hk hℓ
  f_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.f_eq k ℓ hk hℓ
  ft_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.ft_eq k ℓ hk hℓ
  G_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.G_eq k ℓ hk hℓ
  omegaTK_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.omegaTK_eq k ℓ hk hℓ

lemma q5Rect_eq (k : Fin 4) :
    q5Rect k = fRect k 3 - fRect k 2 * wuRect k := by
  dsimp only [q5Rect, wuRect, fRect]; ring

lemma RRect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) :
    secRes sU1xTK hℓ (RRect ℓ) = T.L.1 ^ 6 * secRes sU1xTK hk (RRect k) := by
  have hP4 : ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) R1) ^ 3 * MvPolynomial.X 2).IsHomogeneous 4 := by
    simpa using ((MvPolynomial.isHomogeneous_X R1 0).pow 3).mul (MvPolynomial.isHomogeneous_X R1 2)
  dsimp only [RRect]
  rw [map_mul (secRes sU1xTK hℓ), map_mul (secRes sU1xTK hk), T.u_eq, T.dehom_eq _ hP4]; ring

lemma q5Rect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) :
    secRes sU1xTK hℓ (q5Rect ℓ) = T.L.1 ^ 4 * secRes sU1xTK hk (q5Rect k) := by
  dsimp only [q5Rect]
  simp only [map_mul, map_pow, map_ofNat, T.dehom_eq Q1_R1 (polyQ1_isHomogeneous zVarsR1)]; ring

lemma wuRect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) :
    secRes sU1xTK hℓ (wuRect ℓ) = T.L.1 ^ 2 * secRes sU1xTK hk (wuRect k) := by
  dsimp only [wuRect]
  simp only [map_sub, map_mul, map_ofNat, T.u_eq, T.dehom_eq Q1_R1 (polyQ1_isHomogeneous zVarsR1)]; ring

lemma isUnit_cov6Gen_on_open24 (rk : Fin 6 × Fin 4) :
    IsUnit (secRes sU1xTK (open24_le_rectOpen rk) (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1)) := by
  let hloc := (isAffineOpen_rectOpen rk.2).isLocalization_basicOpen
    (secToΓ sU1xTK (rectOpen rk.2) (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1))
  let _ : Algebra (Sec sU1xTK (rectOpen rk.2)) (Sec sU1xTK (open24 rk)) :=
    (secRes sU1xTK (open24_le_rectOpen rk)).toRingHom.toAlgebra
  have _ : IsLocalization.Away (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1) (Sec sU1xTK (open24 rk)) := hloc
  exact IsLocalization.Away.algebraMap_isUnit (S := Sec sU1xTK (open24 rk)) _

/-- Helper: any finite intersection `opensInter U α` where `α 0` is a basic open of `rectOpen k`
and each `U (α i)` is a basic open of `rectOpen (k_i)` is a basic open of `rectOpen k`! -/
lemma isLocalization_away_basicOpen_inter {X : Scheme.{0}} {sX : X ⟶ SpecK} {R : X.Opens}
    (hR : IsAffineOpen R) {n : ℕ} (W : Fin (n + 1) → X.Opens)
    (hW : ∀ i : Fin (n + 1), ∃ g : Sec sX R, W i ⊓ R = X.basicOpen (secToΓ sX R g))
    (hW0 : W 0 ≤ R) :
    ∃ g : Sec sX R,
      letI : Algebra (Sec sX R) (Sec sX (⨅ i : Fin (n + 1), W i)) :=
        (secRes sX (iInf_le W 0 |>.trans hW0)).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sX (⨅ i : Fin (n + 1), W i)) := by
  choose g hg using hW
  refine ⟨∏ i : Fin (n + 1), g i, ?_⟩
  have heq : (⨅ i : Fin (n + 1), W i) =
      X.basicOpen (secToΓ sX R (∏ i : Fin (n + 1), g i)) := by
    have hinf : (⨅ i : Fin (n + 1), W i) = ⨅ i : Fin (n + 1), (W i ⊓ R) := by
      refine le_antisymm (le_iInf fun i => le_inf (iInf_le W i) ((iInf_le W 0).trans hW0))
        (le_iInf fun i => (iInf_le _ i).trans inf_le_left)
    rw [hinf]
    simp_rw [hg]
    have hprod : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
        (⨅ i ∈ s, X.basicOpen (secToΓ sX R (g i))) =
          X.basicOpen (secToΓ sX R (∏ i ∈ s, g i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact (Finset.not_nonempty_empty h).elim
      | @insert a s ha ih =>
        intro _
        rw [Finset.iInf_insert, Finset.prod_insert ha]
        by_cases hne : s.Nonempty
        · rw [ih hne]
          exact (Scheme.basicOpen_mul X (secToΓ sX R (g a)) (secToΓ sX R (∏ i ∈ s, g i))).symm
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp
    have h1 := hprod Finset.univ Finset.univ_nonempty
    simpa only [iInf_univ, Finset.mem_univ, iInf_pos] using h1
  have hloc := hR.isLocalization_basicOpen (secToΓ sX R (∏ i : Fin (n + 1), g i))
  have htrans : ∀ (U : X.Opens) (hU : U ≤ R) (hUeq : U = X.basicOpen (secToΓ sX R (∏ i : Fin (n + 1), g i))),
      letI : Algebra (Sec sX R) (Sec sX U) := (secRes sX hU).toRingHom.toAlgebra
      IsLocalization.Away (∏ i : Fin (n + 1), g i) (Sec sX U) := by
    intro U hU hUeq
    subst hUeq
    exact hloc
  exact htrans (⨅ i : Fin (n + 1), W i) ((iInf_le W 0).trans hW0) heq

/-- Any `open24 (r, ℓ) ⊓ rectOpen k` is a basic open of `rectOpen k` (by `coordRect k ℓ` and `cov6Gen`)! -/
lemma open24_inf_rectOpen_eq_basicOpen (r : Fin 6) (ℓ k : Fin 4) :
    ∃ g : Sec sU1xTK (rectOpen k),
      open24 (r, ℓ) ⊓ rectOpen k = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g) := by
  let g1 : Sec sU1xTK (rectOpen k) := coordRect k ℓ
  let g2 : Sec sU1xTK (rectOpen k) := cov6Gen (fRect k) (q5Rect k) r
  refine ⟨g1 * g2, ?_⟩
  change open24 (r, ℓ) ⊓ rectOpen k =
    U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g1 * secToΓ sU1xTK (rectOpen k) g2)
  rw [Scheme.basicOpen_mul]
  -- First show `rectOpen ℓ ⊓ rectOpen k = basicOpen (coordRect k ℓ)`:
  have hrect : rectOpen ℓ ⊓ rectOpen k = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g1) := by
    have h1 : tkOpen4 ℓ ⊓ tkOpen4 k =
        T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) := by
      let xk := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)
      let ιk := Proj.awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
      have hrk : ιk.opensRange = tkOpen4 k :=
        Proj.opensRange_awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
      have hle : ⊤ ≤ ιk ⁻¹ᵁ tkOpen4 k := by
        rw [← hrk]; exact ιk.preimage_opensRange.ge
      have helem : HomogeneousLocalization.Away.isLocalizationElem
          (ofBase_X_mem_TKGrad k) (ofBase_X_mem_TKGrad ℓ) = tkCoordAlg k ℓ := by
        apply HomogeneousLocalization.val_injective
        simp only [HomogeneousLocalization.Away.isLocalizationElem, tkCoordAlg,
          HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
      have hpre_LHS : ιk ⁻¹ᵁ (tkOpen4 ℓ ⊓ tkOpen4 k) = PrimeSpectrum.basicOpen (tkCoordAlg k ℓ) := by
        rw [Scheme.Hom.preimage_inf, eq_top_iff.mpr hle, inf_top_eq, ← helem]
        exact Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
          (ofBase_X_mem_TKGrad ℓ) Nat.zero_lt_one
      have hpre_RHS : ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) =
          PrimeSpectrum.basicOpen (tkCoordAlg k ℓ) := by
        rw [Scheme.preimage_basicOpen]
        have hres_top := Scheme.basicOpen_res (Spec (CommRingCat.of (TKChartRing k)))
          ((ιk.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))))
          (homOfLE hle).op
        rw [top_inf_eq] at hres_top
        rw [← hres_top]
        change (Spec (CommRingCat.of (TKChartRing k))).basicOpen
          ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k (tkCoordAlg k ℓ))) = _
        rw [basicOpen_eq_of_affine']
        have hinv : (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom
            ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k (tkCoordAlg k ℓ))) =
            tkCoordAlg k ℓ :=
          (tkChartSecEquiv k).symm_apply_apply (tkCoordAlg k ℓ)
        rw [hinv]
      have hpre_eq : ιk ⁻¹ᵁ (tkOpen4 ℓ ⊓ tkOpen4 k) =
          ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) :=
        hpre_LHS.trans hpre_RHS.symm
      apply Opens.ext; ext p; constructor
      · intro hp
        obtain ⟨q, hqp⟩ := hrk.symm ▸ hp.2
        have hq : q ∈ ιk ⁻¹ᵁ (tkOpen4 ℓ ⊓ tkOpen4 k) := by
          rw [Scheme.Hom.mem_preimage, hqp]; exact hp
        rw [hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
        exact hq
      · intro hp
        obtain ⟨q, hqp⟩ := hrk.symm ▸ T_K.basicOpen_le _ hp
        have hq : q ∈ ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) := by
          rw [Scheme.Hom.mem_preimage, hqp]; exact hp
        rw [← hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
        exact hq
    have hpre := congrArg (prodDataU1xTK.π₂ ⁻¹ᵁ ·) h1
    rw [Scheme.Hom.preimage_inf, ← rectOpen_eq_preimage ℓ, ← rectOpen_eq_preimage k,
      Scheme.preimage_basicOpen] at hpre
    have hres_g1 := Scheme.basicOpen_res U1_x_TK
      ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))))
      (homOfLE (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))).op
    have hle_bo : U1_x_TK.basicOpen
        ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ)))) ≤
        prodRect prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k) := by
      change _ ≤ rectOpen k
      rw [rectOpen_eq_preimage k]
      exact U1_x_TK.basicOpen_le _
    rw [inf_eq_right.mpr hle_bo] at hres_g1
    exact hpre.trans hres_g1.symm
  -- Now intersect with `open24 (r, ℓ)`: on `W := rectOpen ℓ ⊓ rectOpen k`, `cov6Gen ℓ r = L^w * cov6Gen k r`!
  set W := rectOpen ℓ ⊓ rectOpen k
  have hWk : W ≤ rectOpen k := inf_le_right
  have hWℓ : W ≤ rectOpen ℓ := inf_le_left
  let T := mkRectTransData k ℓ hWk hWℓ
  have hscale : ∃ w : ℕ, secRes sU1xTK hWℓ (cov6Gen (fRect ℓ) (q5Rect ℓ) r) =
      T.L.1 ^ w * secRes sU1xTK hWk (cov6Gen (fRect k) (q5Rect k) r) := by
    fin_cases r
    · exact ⟨gysinWt 0, T.f_eq 0⟩
    · exact ⟨gysinWt 1, T.f_eq 1⟩
    · exact ⟨gysinWt 2, T.f_eq 2⟩
    · exact ⟨gysinWt 3, T.f_eq 3⟩
    · exact ⟨gysinWt 4, T.f_eq 4⟩
    · exact ⟨4, q5Rect_trans T⟩
  obtain ⟨w, hw⟩ := hscale
  have hres_ℓ : open24 (r, ℓ) ⊓ rectOpen k =
      U1_x_TK.basicOpen (secToΓ sU1xTK W (secRes sU1xTK hWℓ (cov6Gen (fRect ℓ) (q5Rect ℓ) r))) := by
    have h1 := Scheme.basicOpen_res U1_x_TK
      (secToΓ sU1xTK (rectOpen ℓ) (cov6Gen (fRect ℓ) (q5Rect ℓ) r)) (homOfLE hWℓ).op
    change open24 (r, ℓ) ⊓ rectOpen k =
      U1_x_TK.basicOpen ((U1_x_TK.presheaf.map (homOfLE hWℓ).op).hom
        (secToΓ sU1xTK (rectOpen ℓ) (cov6Gen (fRect ℓ) (q5Rect ℓ) r)))
    rw [h1]
    apply Opens.ext; ext x; constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨⟨open24_le_rectOpen (r, ℓ) hx1, hx2⟩, hx1⟩
    · rintro ⟨⟨_, hx2⟩, hx1⟩; exact ⟨hx1, hx2⟩
  have hres_k : U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g1) ⊓
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g2) =
      U1_x_TK.basicOpen (secToΓ sU1xTK W (secRes sU1xTK hWk g2)) := by
    rw [← hrect]
    exact (Scheme.basicOpen_res U1_x_TK (secToΓ sU1xTK (rectOpen k) g2) (homOfLE hWk).op).symm
  rw [hres_ℓ, hres_k, hw]
  -- Multiplying by unit `T.L.1 ^ w` does not change `basicOpen`!
  change U1_x_TK.basicOpen
      (secToΓ sU1xTK W (T.L.1 ^ w) * secToΓ sU1xTK W (secRes sU1xTK hWk g2)) = _
  rw [Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit U1_x_TK (show IsUnit (secToΓ sU1xTK W (T.L.1 ^ w)) from T.L.isUnit.pow w),
    inf_eq_right.mpr (U1_x_TK.basicOpen_le _)]

lemma one_mem_span_artRect (k : Fin 4) :
    (1 : Sec sU1xTK (rectOpen k)) ∈
      Ideal.span (Set.range fun j : Fin 4 => cov6Gen (fRect k) (q5Rect k) (artIdx j)) := by
  set I := Ideal.span (Set.range fun j : Fin 4 => cov6Gen (fRect k) (q5Rect k) (artIdx j))
  have hgen : ∀ j : Fin 4, dehom k (MvPolynomial.map zPolyToR1 (gensArtZPoly j)) ∈ I := by
    intro j
    have hz : (fun i : Fin 45 => zPolyToR1 (zVars i)) = zVarsR1 := by
      funext i; simp [zVars, zPolyToR1]
    fin_cases j
    · change dehom k (MvPolynomial.map zPolyToR1 (polyQ2 zVars)) ∈ I
      rw [map_polyQ2, hz]; exact Ideal.subset_span ⟨0, rfl⟩
    · change dehom k (MvPolynomial.map zPolyToR1 (polyCurveH zVars)) ∈ I
      rw [map_polyCurveH, hz]; exact Ideal.subset_span ⟨1, rfl⟩
    · have hmap3 : MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2) =
          MvPolynomial.C (3 : R1) * Q1_R1 ^ 2 := by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_ofNat, map_pow, map_polyQ1, hz]; rfl
      change dehom k (MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2)) ∈ I
      rw [hmap3, map_mul, map_pow, dehom_C, map_ofNat]
      exact Ideal.subset_span ⟨2, rfl⟩
    · change dehom k (MvPolynomial.map zPolyToR1 (polyG2 zVars)) ∈ I
      rw [map_polyG2, hz]; exact Ideal.subset_span ⟨3, rfl⟩
  let e : FptMonomials.Exp := Finsupp.single k 37
  have he : e 0 + e 1 + e 2 + e 3 = 37 := by fin_cases k <;> simp [e]
  obtain ⟨q, _, hq⟩ := deg37_Art_of_unit zPolyToR1 isUnit_zPolyToR1_deltaArt e he
  have h1 : dehom k (MvPolynomial.monomial e (1 : R1)) = 1 := by
    rw [MvPolynomial.monomial_eq, map_mul, dehom_C, map_one, one_mul, Finsupp.prod_single_index (by simp),
      map_pow, dehom_X_self, one_pow]
  rw [← h1, hq, map_sum]
  exact Ideal.sum_mem I fun j _ => by rw [map_mul]; exact Ideal.mul_mem_left I _ (hgen j)

lemma cov24_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 24) :
    let k0 := (e24.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov24.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov24.open_ α 0).trans (open24_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov24.open_ α)) :=
  isLocalization_away_basicOpen_inter (isAffineOpen_rectOpen (e24.symm (α 0)).2)
    (fun i => cov24.open_ (α i))
    (fun i => open24_inf_rectOpen_eq_basicOpen (e24.symm (α i)).1 (e24.symm (α i)).2 (e24.symm (α 0)).2)
    (open24_le_rectOpen (e24.symm (α 0)))

/-- Helper: unit `cov6Gen (fRect k0) (q5Rect k0) r_i` on any `W ≤ open24 (r_i, k_i) ⊓ rectOpen k0`. -/
lemma isUnit_cov6Gen_on_inter {k0 : Fin 4} {rk : Fin 6 × Fin 4} {W : U1_x_TK.Opens}
    (hk0 : W ≤ rectOpen k0) (hrk : W ≤ open24 rk) :
    IsUnit (secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) rk.1)) := by
  have hWℓ : W ≤ rectOpen rk.2 := hrk.trans (open24_le_rectOpen rk)
  let T := mkRectTransData k0 rk.2 hk0 hWℓ
  have huℓ : IsUnit (secRes sU1xTK hWℓ (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1)) := by
    have h1 := AlgHom.congr_fun (secRes_comp sU1xTK hrk (open24_le_rectOpen rk))
      (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1)
    rw [← h1]
    exact (isUnit_cov6Gen_on_open24 rk).map (secRes sU1xTK hrk).toRingHom
  have hscale : ∃ w : ℕ, secRes sU1xTK hWℓ (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1) =
      T.L.1 ^ w * secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) rk.1) := by
    rcases rk with ⟨r, ℓ⟩
    fin_cases r
    · exact ⟨gysinWt 0, T.f_eq 0⟩
    · exact ⟨gysinWt 1, T.f_eq 1⟩
    · exact ⟨gysinWt 2, T.f_eq 2⟩
    · exact ⟨gysinWt 3, T.f_eq 3⟩
    · exact ⟨gysinWt 4, T.f_eq 4⟩
    · exact ⟨4, q5Rect_trans T⟩
  obtain ⟨w, hw⟩ := hscale
  rw [hw] at huℓ
  exact (IsUnit.mul_iff.mp huℓ).2

lemma dtMulOmegaTK4_res (k : Fin 4) {W V : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (hVW : V ≤ W)
    (c : Sec sU1xTK W) :
    deRhamSecRes sU1xTK hVW 4 (dtMulOmegaTK4 k hW c) =
      dtMulOmegaTK4 k (hVW.trans hW) (secRes sU1xTK hVW c) := by
  apply Subtype.ext
  change deRhamAlgMap (secRes sU1xTK hVW) _ = _
  rw [dtMulOmegaTK4, map_mul, deRhamAlgMap_ι, kaehlerMap_D, deRhamAlgMap_smul]
  have ht : secRes sU1xTK hVW (secRes sU1xTK hW (tRect k)) = secRes sU1xTK (hVW.trans hW) (tRect k) :=
    AlgHom.congr_fun (secRes_comp sU1xTK hVW hW) (tRect k)
  have hOm : deRhamAlgMap (secRes sU1xTK hVW) (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1 =
      (deRhamMap (secRes sU1xTK (hVW.trans hW)) 3 (omegaTK3Rect k)).1 := by
    change (deRhamMap (secRes sU1xTK hVW) 3 (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k))).1 = _
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, secRes_comp]
  rw [ht, hOm]; rfl

lemma dtMulOmegaTK4_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (c : Sec sU1xTK W) :
    dtMulOmegaTK4 ℓ hℓ c = dtMulOmegaTK4 k hk c := by
  let T := mkRectTransData k ℓ hk hℓ
  apply Subtype.ext
  change ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xTK hℓ (tRect ℓ))) *
      (c • (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1) = _
  rw [T.t_eq, T.omegaTK_eq]; rfl

lemma dtMulOmegaTK4_zero (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) :
    dtMulOmegaTK4 k hW 0 = 0 := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((0 : Sec sU1xTK W) • _) = 0
  rw [zero_smul, mul_zero]

lemma dtMulOmegaTK4_add (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (c₁ c₂ : Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (c₁ + c₂) = dtMulOmegaTK4 k hW c₁ + dtMulOmegaTK4 k hW c₂ := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((c₁ + c₂) • _) =
    ExteriorAlgebra.ι _ _ * (c₁ • _) + ExteriorAlgebra.ι _ _ * (c₂ • _)
  rw [add_smul, mul_add]

lemma dtMulOmegaTK4_zsmul (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (n : ℤ) (c : Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (n • c) = n • dtMulOmegaTK4 k hW c := by
  apply Subtype.ext
  change ExteriorAlgebra.ι _ _ * ((n • c) • _) = n • (ExteriorAlgebra.ι _ _ * (c • _))
  rw [smul_assoc, mul_smul_comm]

lemma dtMulOmegaTK4_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {W : U1_x_TK.Opens}
    (hW : W ≤ rectOpen k) (c : ι → Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaTK4 k hW (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dtMulOmegaTK4_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dtMulOmegaTK4_add, ih]

lemma bridge6Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 r3 : Fin 6) :
    bridge6Scalar ℓ hℓ r0 r1 r2 r3 = bridge6Scalar k hk r0 r1 r2 r3 := by
  let T := mkRectTransData k ℓ hk hℓ
  dsimp only [bridge6Scalar]
  have hf_eq : (secRes sU1xTK hℓ ∘ fRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ fRect k) m := by
    funext m; exact T.f_eq m
  rw [T.ft_eq 1, hf_eq, q5Rect_trans T, wuRect_trans T, RRect_trans T,
    bridge6_scale T.L (secRes sU1xTK hk ∘ fRect k)]
  have h1 : gysinWt 1 = 3 := rfl
  rw [h1]
  have hL9 : T.L.1 ^ 9 * (T.L⁻¹.1) ^ 9 = 1 := by rw [← mul_pow, T.L.mul_inv, one_pow]
  linear_combination
    (secRes sU1xTK hk (ftRect k 1) *
      bridge6 (secRes sU1xTK hk ∘ fRect k) (secRes sU1xTK hk (q5Rect k)) (secRes sU1xTK hk (wuRect k))
        r0 r1 r2 r3 * secRes sU1xTK hk (RRect k)) * hL9

lemma bridge6Cocycle_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) :
    (bridge6Cocycle p q hpq : cechObj sU1xTK cov24.open_ p q) = 0 := by
  unfold bridge6Cocycle
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma bridge6Cocycle_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7))
    (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin cov24.m) :
    bridge6Cocycle p q hpq α = 0 :=
  congrFun (bridge6Cocycle_eq_zero_of_ne hpq hne) α

lemma hρ20 (a : Fin 20) : cov20.open_ a ≤ cov24.open_ (ρ20 a) := by
  dsimp only [cov20, cov24, ρ20]
  rw [Equiv.symm_apply_apply, open24_castSucc_eq_open20]

lemma lambda3Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 r3 : Fin 5) :
    lambda3Scalar ℓ hℓ r0 r1 r2 r3 = lambda3Scalar k hk r0 r1 r2 r3 := by
  let T := mkRectTransData k ℓ hk hℓ
  dsimp only [lambda3Scalar]
  have hf : (secRes sU1xTK hℓ ∘ fRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ fRect k) m :=
    funext T.f_eq
  have hft : (secRes sU1xTK hℓ ∘ ftRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ ftRect k) m :=
    funext T.ft_eq
  rw [hf, hft, RRect_trans T, lambda3_scale T.L]
  have hL6 : T.L.1 ^ 6 * (T.L⁻¹.1) ^ 6 = 1 := by rw [← mul_pow, T.L.mul_inv, one_pow]
  linear_combination (lambda3 (K := K) (secRes sU1xTK hk ∘ fRect k) (secRes sU1xTK hk ∘ ftRect k)
    r0 r1 r2 r3 * secRes sU1xTK hk (RRect k)) * hL6

lemma mu2Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 : Fin 5) :
    mu2Scalar ℓ hℓ r0 r1 r2 = mu2Scalar k hk r0 r1 r2 := by
  let T := mkRectTransData k ℓ hk hℓ
  dsimp only [mu2Scalar]
  have hf : (secRes sU1xTK hℓ ∘ fRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ fRect k) m :=
    funext T.f_eq
  have hft : (secRes sU1xTK hℓ ∘ ftRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ ftRect k) m :=
    funext T.ft_eq
  rw [hf, hft, RRect_trans T, mu2_scale T.L]
  have hL6 : T.L.1 ^ 6 * (T.L⁻¹.1) ^ 6 = 1 := by rw [← mul_pow, T.L.mul_inv, one_pow]
  linear_combination (mu2 (K := K) (secRes sU1xTK hk ∘ fRect k) (secRes sU1xTK hk ∘ ftRect k)
    r0 r1 r2 * secRes sU1xTK hk (RRect k)) * hL6

lemma lambda3Cocycle_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) :
    (lambda3Cocycle p q hpq : cechObj sU1xTK cov20.open_ p q) = 0 := by
  unfold lambda3Cocycle
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma lambda3Cocycle_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7))
    (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin cov20.m) :
    lambda3Cocycle p q hpq α = 0 :=
  congrFun (lambda3Cocycle_eq_zero_of_ne hpq hne) α

lemma mu2Cochain_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6)) (hne : ¬ (p = 4 ∧ q = 2)) :
    (mu2Cochain p q hpq : cechObj sU1xTK cov20.open_ p q) = 0 := by
  unfold mu2Cochain
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma mu2Cochain_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 4 ∧ q = 2)) (α : Fin (q + 1) → Fin cov20.m) :
    mu2Cochain p q hpq α = 0 :=
  congrFun (mu2Cochain_eq_zero_of_ne hpq hne) α

/-- Helper: `cov20` intersection is a basic localization of `rectOpen (e20.symm (α 0)).2`. -/
lemma cov20_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 20) :
    let k0 := (e20.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov20.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov20.open_ α)) :=
  isLocalization_away_basicOpen_inter (isAffineOpen_rectOpen (e20.symm (α 0)).2)
    (fun i => cov20.open_ (α i))
    (fun i => by
      have h := open24_inf_rectOpen_eq_basicOpen (e20.symm (α i)).1.castSucc (e20.symm (α i)).2 (e20.symm (α 0)).2
      rwa [open24_castSucc_eq_open20] at h)
    (open20_le_rectOpen (e20.symm (α 0)))

end FptGysinBindChart

end

universe u

theorem solution : FptGysinBindChart.GysinBindChartCoversBundle.{u} where
  q5Rect_eq := FptGysinBindChart.q5Rect_eq
  RRect_trans := FptGysinBindChart.RRect_trans
  q5Rect_trans := FptGysinBindChart.q5Rect_trans
  wuRect_trans := FptGysinBindChart.wuRect_trans
  isUnit_cov6Gen_on_open24 := FptGysinBindChart.isUnit_cov6Gen_on_open24
  isLocalization_away_basicOpen_inter := FptGysinBindChart.isLocalization_away_basicOpen_inter
  open24_inf_rectOpen_eq_basicOpen := FptGysinBindChart.open24_inf_rectOpen_eq_basicOpen
  one_mem_span_artRect := FptGysinBindChart.one_mem_span_artRect
  cov24_opensInter_isLocalization := FptGysinBindChart.cov24_opensInter_isLocalization
  isUnit_cov6Gen_on_inter := FptGysinBindChart.isUnit_cov6Gen_on_inter
  dtMulOmegaTK4_res := FptGysinBindChart.dtMulOmegaTK4_res
  dtMulOmegaTK4_chart_change := FptGysinBindChart.dtMulOmegaTK4_chart_change
  dtMulOmegaTK4_zero := FptGysinBindChart.dtMulOmegaTK4_zero
  dtMulOmegaTK4_add := FptGysinBindChart.dtMulOmegaTK4_add
  dtMulOmegaTK4_zsmul := FptGysinBindChart.dtMulOmegaTK4_zsmul
  dtMulOmegaTK4_sum := FptGysinBindChart.dtMulOmegaTK4_sum
  bridge6Scalar_chart_change := FptGysinBindChart.bridge6Scalar_chart_change
  bridge6Cocycle_eq_zero_of_ne := FptGysinBindChart.bridge6Cocycle_eq_zero_of_ne
  bridge6Cocycle_apply_eq_zero_of_ne := FptGysinBindChart.bridge6Cocycle_apply_eq_zero_of_ne
  hρ20 := FptGysinBindChart.hρ20
  lambda3Scalar_chart_change := FptGysinBindChart.lambda3Scalar_chart_change
  mu2Scalar_chart_change := FptGysinBindChart.mu2Scalar_chart_change
  lambda3Cocycle_eq_zero_of_ne := FptGysinBindChart.lambda3Cocycle_eq_zero_of_ne
  lambda3Cocycle_apply_eq_zero_of_ne := FptGysinBindChart.lambda3Cocycle_apply_eq_zero_of_ne
  mu2Cochain_eq_zero_of_ne := FptGysinBindChart.mu2Cochain_eq_zero_of_ne
  mu2Cochain_apply_eq_zero_of_ne := FptGysinBindChart.mu2Cochain_apply_eq_zero_of_ne
  cov20_opensInter_isLocalization := FptGysinBindChart.cov20_opensInter_isLocalization

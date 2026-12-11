-- Prove2me | solution 2 for SpecBeyondKW.corollary_4_11
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:47:45.111633+00:00
-- url     : https://prove2.me/submissions/00d8b640-dd2d-41db-b89f-8f16b1fb698a

import Mathlib
import Definitions.hex_19.hex_69.Def_SpecBeyondKW_ZVariable
import Theorems.hex_31.hex_da.Thm_HKOT23_BHH_local_haar_moments
import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Theorems.hex_8c.hex_ac.Thm_QuantumOnePCA369_PauliPCA_hermitian_courant_fischer

set_option autoImplicit false

noncomputable section
set_option autoImplicit false
open Matrix MeasureTheory ProbabilityTheory MixedCloning.Optimal Set Equiv
open scoped Matrix ComplexConjugate ComplexOrder ENNReal

namespace SpecBeyondKW.Lemma43

private theorem gamma_laplace (m : ℕ) (r b : ℝ) (hm : 0 < m) (hr : 0 < r)
    (hb : b < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (b * x)) ∂gammaMeasure m r =
      ENNReal.ofReal ((r / (r - b)) ^ m) := by
  have hrate : 0 < r - b := sub_pos.mpr hb
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume (show Measurable (gammaPDF m r) from (measurable_gammaPDFReal _ _).ennreal_ofReal) (by fun_prop)]
  have h (x : ℝ) : gammaPDF m r x * ENNReal.ofReal (Real.exp (b * x)) =
      ENNReal.ofReal ((r / (r - b)) ^ m) * gammaPDF m (r - b) x := by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc (r ^ (m : ℝ) / Real.Gamma m * x ^ ((m : ℝ) - 1)), ← Real.exp_add, show -(r * x) + b * x = -((r - b) * x) by ring,
        Real.rpow_natCast, Real.rpow_natCast, div_pow]
      field_simp
    · rw [gammaPDF_of_neg (lt_of_not_ge hx), gammaPDF_of_neg (lt_of_not_ge hx), zero_mul, mul_zero]
  change (∫⁻ x, gammaPDF m r x * ENNReal.ofReal (Real.exp (b * x))) = _
  simp_rw [h]
  rw [lintegral_const_mul _ (show Measurable (gammaPDF m (r - b)) from (measurable_gammaPDFReal _ _).ennreal_ofReal), lintegral_gammaPDF_eq_one hm' hrate, mul_one]



private abbrev E (ι : Type) := EuclideanSpace ℂ ι

private theorem unitary_column_exists {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : ι) (x : E ι) (hx : ‖x‖ = 1) :
    ∃ U : Matrix.unitaryGroup ι ℂ, (U : Matrix ι ι ℂ) *ᵥ Pi.single j 1 = x := by
  let v : ι → E ι := fun _ => x
  have hv : Orthonormal ℂ (Set.domRestrict {i | i = j} v) := by
    rw [orthonormal_iff_ite]
    intro i k
    have h : i = k := Subtype.ext (i.property.trans k.property.symm)
    subst k
    change inner ℂ x x = _
    split_ifs with heq
    · simp [inner_self_eq_norm_sq_to_K, hx]
    · exact (heq rfl).elim
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (E ι) = Fintype.card ι)
  let U : Matrix.unitaryGroup ι ℂ :=
    ⟨(EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U, ?_⟩
  rw [Matrix.mulVec_single_one]
  have hbj : b j = x := hb j rfl
  funext i
  change b j i = x i
  rw [hbj]

private def unitaryIso {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : E ι ≃ₗᵢ[ℂ] E ι := by
  let T : E ι →ₗ[ℂ] E ι := (U : Matrix ι ι ℂ).toEuclideanLin
  let S : E ι →ₗ[ℂ] E ι := (star (U : Matrix ι ι ℂ)).toEuclideanLin
  have hT (x : E ι) : ⇑(T x) = (U : Matrix ι ι ℂ) *ᵥ x := rfl
  have hS (x : E ι) : ⇑(S x) = star (U : Matrix ι ι ℂ) *ᵥ x := rfl
  refine { toLinearEquiv := LinearEquiv.ofLinearMap T S ?_ ?_, norm_map' := ?_ }
  · ext x i
    change (T (S x)) i = x i
    rw [show (T (S x)) i = (((U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ)) *ᵥ x) i by
      simp only [← mulVec_mulVec, ← hS, ← hT], ← Unitary.coe_star, Unitary.coe_mul_star_self U, one_mulVec]
  · ext x i
    change (S (T x)) i = x i
    rw [show (S (T x)) i = ((star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *ᵥ x) i by
      simp only [← mulVec_mulVec, ← hS, ← hT], show star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 from Unitary.coe_star_mul_self U, one_mulVec]
  · intro x
    have hinner : inner ℂ (T x) (T x) = inner ℂ x x := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, hT, Matrix.star_mulVec]
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, mulVec_mulVec]
      change star x.ofLp ⬝ᵥ ((star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *ᵥ x) = _
      rw [show star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 from Unitary.coe_star_mul_self U, one_mulVec, dotProduct_comm]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    change ((‖T x‖ : ℝ) : ℂ)^2 = ((‖x‖ : ℝ) : ℂ)^2 at hinner
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hinner

private theorem unitaryIso_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (x : E ι) :
    ⇑(unitaryIso U x) = (U : Matrix ι ι ℂ) *ᵥ x := rfl

private theorem unitaryIso_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) (x : E ι) : unitaryIso (U * V) x = unitaryIso U (unitaryIso V x) := by
  apply (EuclideanSpace.equiv ι ℂ).injective
  change ⇑(unitaryIso (U * V) x) = ⇑(unitaryIso U (unitaryIso V x))
  simp only [unitaryIso_apply, Submonoid.coe_mul, mulVec_mulVec]

private theorem continuous_unitaryIso {ι : Type} [Fintype ι] [DecidableEq ι] :
    Continuous (fun p : Matrix.unitaryGroup ι ℂ × E ι => unitaryIso p.1 p.2) := by
  apply (EuclideanSpace.equiv ι ℂ).symm.continuous.comp
  change Continuous (fun p : Matrix.unitaryGroup ι ℂ × E ι => ⇑(unitaryIso p.1 p.2))
  simp only [unitaryIso_apply]
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((EuclideanSpace.equiv ι ℂ).continuous.comp continuous_snd)

private def haarAxis {ι : Type} [Fintype ι] (h : 0 < Fintype.card ι) : E (Fin (Fintype.card ι)) :=
  EuclideanSpace.single (⟨0, h⟩ : Fin (Fintype.card ι)) 1

private def haarCoordinate (ι : Type) [Fintype ι] : E ι ≃ₗᵢ[ℂ] E (Fin (Fintype.card ι)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fintype.equivFin ι)

private def haarDirection {ι : Type} [Fintype ι] (h : 0 < Fintype.card ι)
    (U : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ) : E ι :=
  (haarCoordinate ι).symm (unitaryIso U (haarAxis h))

private theorem haarDirection_norm {ι : Type} [Fintype ι] (h : 0 < Fintype.card ι)
    (U : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ) : ‖haarDirection h U‖ = 1 := by
  simp [haarDirection, haarAxis]

private theorem haarDirection_map {ι : Type} [Fintype ι] (h : 0 < Fintype.card ι) :
    unifPure ι = (haar (Fintype.card ι)).map fun U => ⇑(haarDirection h U) := by
  rw [unifPure, dif_pos h]
  congr 1
  funext U
  change _ = ⇑((haarCoordinate ι).symm (unitaryIso U (haarAxis h)))
  rw [haarCoordinate, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

private theorem haar_angular_average {ι : Type} [Fintype ι]
    (h : 0 < Fintype.card ι) (f : E ι → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : E ι, f x) = ∫⁻ U, (∫⁻ x : E ι, f (‖x‖ • haarDirection h U)) ∂haar (Fintype.card ι) := by
  let μ := haar (Fintype.card ι)
  have : μ.IsHaarMeasure := by dsimp [μ, haar]; infer_instance
  have : μ.IsMulRightInvariant := by
    constructor
    intro g
    have : IsProbabilityMeasure (μ.map (· * g)) := Measure.isProbabilityMeasure_map (by fun_prop)
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  let e := haarCoordinate ι
  let T (U : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ) : E ι ≃ₗᵢ[ℂ] E ι :=
    e.trans ((unitaryIso U).trans e.symm)
  have hmp U : MeasurePreserving (T U) (volume : Measure (E ι)) volume := by
    let Q : E ι ≃ₗᵢ[ℝ] E ι :=
      { toLinearEquiv := (T U).toLinearEquiv.restrictScalars ℝ, norm_map' := (T U).norm_map }
    exact Q.measurePreserving
  have hmeas : Measurable fun p : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ × E ι => f (T p.1 p.2) := by
    apply hf.comp (e.symm.continuous.comp (continuous_unitaryIso.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))).measurable
  calc
    _ = ∫⁻ U, (∫⁻ x : E ι, f (T U x)) ∂haar (Fintype.card ι) := by
      simp_rw [(fun U => (hmp U).lintegral_comp hf)]
      simp
    _ = ∫⁻ x : E ι, ∫⁻ U, f (T U x) ∂haar (Fintype.card ι) :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ x : E ι, ∫⁻ U, f (‖x‖ • haarDirection h U) ∂haar (Fintype.card ι) := by
      apply lintegral_congr
      intro x
      by_cases hx : x = 0
      · simp [hx]
      let y : E (Fin (Fintype.card ι)) := ‖x‖⁻¹ • e x
      have hnorm : ‖y‖ = 1 := by
        rw [norm_smul, e.norm_map, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      obtain ⟨V, hV⟩ := unitary_column_exists (⟨0, h⟩ : Fin (Fintype.card ι)) y hnorm
      have hV' : unitaryIso V (haarAxis h) = y := by
        apply (EuclideanSpace.equiv _ ℂ).injective
        exact hV
      have hy : e x = ‖x‖ • y := by
        dsimp [y]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      have hf' : Measurable (fun U => f (‖x‖ • haarDirection h U)) := by
        apply hf.comp
        exact ((e.symm.continuous.comp (continuous_unitaryIso.comp
          (continuous_id.prodMk (continuous_const (y := haarAxis h))))).const_smul ‖x‖).measurable
      change (∫⁻ U, f (T U x) ∂μ) = ∫⁻ U, f (‖x‖ • haarDirection h U) ∂μ
      rw [← (measurePreserving_mul_right μ V).lintegral_comp hf']
      apply lintegral_congr
      intro U
      congr 1
      change e.symm (unitaryIso U (e x)) = ‖x‖ • e.symm (unitaryIso (U * V) (haarAxis h))
      rw [hy, unitaryIso_mul, hV']
      -- Both complex-linear isometries are real-linear as well.
      simp only [← Complex.coe_smul, map_smul]
    _ = _ := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      apply hf.comp
      exact (continuous_norm.comp continuous_fst |>.smul
        (e.symm.continuous.comp (continuous_unitaryIso.comp
          (continuous_snd.prodMk (continuous_const (y := haarAxis h)))))).measurable



private def radial {ι : Type} [Fintype ι] (n : ℕ) (b : ℝ) (x : E ι) : ℝ :=
  ‖x‖ ^ (2 * n) * Real.exp (-(b * ‖x‖ ^ 2))

private theorem radial_nonneg {ι : Type} [Fintype ι] (n : ℕ) (b : ℝ) (x : E ι) :
    0 ≤ radial n b x := by unfold radial; positivity

private theorem radial_continuous {ι : Type} [Fintype ι] (n : ℕ) (b : ℝ) :
    Continuous (radial (ι := ι) n b) := by unfold radial; fun_prop

private theorem radial_scale {ι : Type} [Fintype ι] (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : E ι, ENNReal.ofReal (radial n b x) =
      ENNReal.ofReal ((b ^ (n + Fintype.card ι))⁻¹) * ∫⁻ x : E ι, ENNReal.ofReal (radial n 1 x) := by
  let L (c : ℝ) : ℝ≥0∞ := ∫⁻ x : E ι, ENNReal.ofReal (radial n c x)
  change L b = _ * L 1
  let r := Real.sqrt b
  have hr : 0 < r := Real.sqrt_pos.mpr hb
  have hr2 : r ^ 2 = b := Real.sq_sqrt hb.le
  have hdim : Module.finrank ℝ (E ι) = 2 * Fintype.card ι := by
    simpa using (Module.finrank_mul_finrank ℝ ℂ (E ι)).symm
  have hmap := Measure.map_addHaar_smul (volume : Measure (E ι)) hr.ne'
  rw [hdim, pow_mul, hr2, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hb.le _))] at hmap
  have hf : Measurable (fun x : E ι => ENNReal.ofReal (radial n 1 x)) := (radial_continuous _ _).measurable.ennreal_ofReal
  have hsmul : Measurable (fun x : E ι => r • x) := by fun_prop
  have hkey : ENNReal.ofReal (b ^ n) * L b = ENNReal.ofReal ((b ^ Fintype.card ι)⁻¹) * L 1 := by
    calc
      _ = ∫⁻ x : E ι, ENNReal.ofReal (radial n 1 (r • x)) := by
        rw [← lintegral_const_mul _ ((radial_continuous n b).measurable.ennreal_ofReal : Measurable (fun x : E ι => ENNReal.ofReal (radial n b x)))]
        apply lintegral_congr
        intro x
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold radial
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, pow_mul r, hr2, mul_pow, hr2, one_mul, mul_assoc]
      _ = ∫⁻ x, ENNReal.ofReal (radial n 1 x) ∂(volume : Measure (E ι)).map (r • ·) :=
        (lintegral_map hf hsmul).symm
      _ = _ := by rw [hmap, lintegral_smul_measure]; rfl
  have hpow : 0 < b ^ n := pow_pos hb _
  calc
    L b = ENNReal.ofReal ((b ^ n)⁻¹) * (ENNReal.ofReal (b ^ n) * L b) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hpow.ne', ENNReal.ofReal_one, one_mul]
    _ = _ := by rw [hkey, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_inv, ← pow_add]

private theorem radial_integrable {ι : Type} [Fintype ι] (n : ℕ) :
    Integrable (radial (ι := ι) n 1) := by
  have hG := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E ι) (b := (1 / 2 : ℝ)) (by norm_num) 0 0
  have hR : Integrable (fun x : E ι => Real.exp (-(1 / 2) * ‖x‖ ^ 2)) := by
    simpa [mul_zero, zero_mul, add_zero, Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re] using hG.norm
  apply (hR.const_mul (2 ^ n * n.factorial : ℝ)).mono' (radial_continuous _ _).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (radial_nonneg _ _ _)]
  have h := Real.pow_div_factorial_le_exp (x := ‖x‖ ^ 2 / 2) (by positivity) n
  have hsmall : ‖x‖ ^ (2 * n) ≤ (2 ^ n * n.factorial : ℝ) * Real.exp (‖x‖ ^ 2 / 2) := by
    rw [div_pow, div_div, div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n * n.factorial)] at h
    rwa [pow_mul, mul_comm]
  unfold radial
  calc
    _ ≤ ((2 ^ n * n.factorial : ℝ) * Real.exp (‖x‖ ^ 2 / 2)) * Real.exp (-(1 * ‖x‖ ^ 2)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring



private def qform {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (x : E ι) : ℝ :=
  expect A x
private def overlap {ι : Type} [Fintype ι] (n : ℕ) (u x : E ι) : ℝ :=
  ‖inner ℂ x u‖ ^ (2*n)
private def gaussianWeight {ι : Type} [Fintype ι] (n : ℕ) (A : Matrix ι ι ℂ) (u x : E ι) : ℝ :=
  overlap n u x * Real.exp (-(qform A x))
private def gaussianIntegral {ι : Type} [Fintype ι] (n : ℕ) (A : Matrix ι ι ℂ) (u : E ι) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (gaussianWeight n A u x)

private theorem continuous_qform {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    Continuous (qform A) := by
  unfold qform expect
  have h := (EuclideanSpace.equiv ι ℂ).continuous
  exact Complex.continuous_re.comp (h.star.dotProduct (continuous_const.matrix_mulVec h))

private theorem continuous_gaussianWeight {ι : Type} [Fintype ι] (n : ℕ) (A : Matrix ι ι ℂ) (u : E ι) :
    Continuous (gaussianWeight n A u) := by
  unfold gaussianWeight overlap
  exact ((continuous_id.inner continuous_const).norm.pow _).mul (Real.continuous_exp.comp (continuous_qform A).neg)

private theorem qform_smul {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (r : ℝ) (x : E ι) :
    qform A (r • x) = r ^ 2 * qform A x := by
  unfold qform expect
  change (star (r • x.ofLp) ⬝ᵥ (A *ᵥ (r • x.ofLp))).re = _
  rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_smul]
  rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem overlap_smul_left {ι : Type} [Fintype ι] (n : ℕ) (u x : E ι) {r : ℝ} (hr : 0 ≤ r) :
    overlap n u (r • x) = r ^ (2*n) * overlap n u x := by
  unfold overlap
  rw [← Complex.coe_smul, inner_smul_left]
  change ‖conj (r : ℂ) * inner ℂ x u‖ ^ (2*n) = _
  rw [Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]

private theorem qform_one {ι : Type} [Fintype ι] [DecidableEq ι] (x : E ι) :
    qform 1 x = ‖x‖ ^ 2 := by
  unfold qform expect
  rw [one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  rw [inner_self_eq_norm_sq_to_K]
  change (((‖x‖ : ℝ) : ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem gaussian_change {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (hdet : B.det ≠ 0) (u : E ι) :
    gaussianIntegral n (B * B) u =
      (ENNReal.ofReal (‖B.det‖ ^ 2))⁻¹ * gaussianIntegral n 1 (B⁻¹.toEuclideanLin u) := by
  let T := B.toEuclideanLin
  let S := B⁻¹.toEuclideanLin
  have hdet' : LinearMap.det T = B.det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis]
    simp [T, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hreal : LinearMap.det (T.restrictScalars ℝ) = ‖B.det‖ ^ 2 := by
    rw [LinearMap.det_restrictScalars, hdet', Algebra.norm_complex_eq]
    exact Complex.normSq_eq_norm_sq _
  have hr : 0 < ‖B.det‖ ^ 2 := pow_pos (norm_pos_iff.mpr hdet) _
  have hvol := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E ι))
    (f := T.restrictScalars ℝ) (hreal ▸ hr.ne')
  rw [hreal, abs_of_nonneg (inv_nonneg.mpr hr.le), ENNReal.ofReal_inv_of_pos hr] at hvol
  have hq x : qform (B * B) x = ‖T x‖ ^ 2 := by
    rw [← qform_one (T x)]
    unfold qform expect
    rw [one_mulVec]
    change (star x.ofLp ⬝ᵥ (B * B) *ᵥ x).re = (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re
    rw [star_mulVec, hB.eq, ← dotProduct_mulVec, mulVec_mulVec]
  have hi x : inner ℂ (T x) (S u) = inner ℂ x u := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change B⁻¹ *ᵥ u ⬝ᵥ star (B *ᵥ x) = _
    rw [star_mulVec, hB.eq, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec, dotProduct_comm]
  have hf := (continuous_gaussianWeight n (1 : Matrix ι ι ℂ) (S u)).measurable.ennreal_ofReal
  calc
    _ = ∫⁻ x, ENNReal.ofReal (gaussianWeight n 1 (S u) (T x)) := by
      apply lintegral_congr
      intro x
      simp [gaussianWeight, overlap, hi, hq, qform_one]
    _ = ∫⁻ x, ENNReal.ofReal (gaussianWeight n 1 (S u) x) ∂(volume : Measure (E ι)).map T :=
      (lintegral_map hf T.continuous_of_finiteDimensional.measurable).symm
    _ = _ := by
      change (∫⁻ x, ENNReal.ofReal (gaussianWeight n 1 (S u) x) ∂(volume : Measure (E ι)).map (T.restrictScalars ℝ)) = _
      rw [hvol, lintegral_smul_measure]
      rfl


private theorem continuous_haarDirection {ι : Type} [Fintype ι] (h : 0 < Fintype.card ι) :
    Continuous (haarDirection h) := by
  unfold haarDirection
  apply (haarCoordinate ι).symm.continuous.comp
  apply (EuclideanSpace.equiv (Fin (Fintype.card ι)) ℂ).symm.continuous.comp
  change Continuous (fun U : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ =>
    ⇑(unitaryIso U (haarAxis h)))
  simp only [unitaryIso_apply]
  exact continuous_subtype_val.matrix_mulVec continuous_const

set_option maxHeartbeats 500000 in
private theorem gaussian_angular {ι : Type} [Fintype ι] (hι : 0 < Fintype.card ι) (n : ℕ)
    (A : Matrix ι ι ℂ) (u : E ι) (hA : ∀ U, 0 < qform A (haarDirection hι U)) :
    gaussianIntegral n A u =
      (∫⁻ U, ENNReal.ofReal (overlap n u (haarDirection hι U) *
        ((qform A (haarDirection hι U)) ^ (n + Fintype.card ι))⁻¹) ∂haar (Fintype.card ι)) *
      ∫⁻ x : E ι, ENNReal.ofReal (radial n 1 x) := by
  unfold gaussianIntegral
  rw [haar_angular_average hι _ (continuous_gaussianWeight n A u).measurable.ennreal_ofReal]
  have H U : (∫⁻ x : E ι, ENNReal.ofReal (gaussianWeight n A u (‖x‖ • haarDirection hι U))) =
      ENNReal.ofReal (overlap n u (haarDirection hι U) *
        ((qform A (haarDirection hι U)) ^ (n + Fintype.card ι))⁻¹) *
      ∫⁻ x : E ι, ENNReal.ofReal (radial n 1 x) := by
    let v := haarDirection hι U
    let a := qform A v
    have hnon : 0 ≤ overlap n u v := by unfold overlap; positivity
    calc
      _ = ∫⁻ x : E ι, ENNReal.ofReal (overlap n u v) * ENNReal.ofReal (radial n a x) := by
        apply lintegral_congr
        intro x
        rw [← ENNReal.ofReal_mul hnon]
        congr 1
        unfold gaussianWeight radial
        rw [qform_smul, overlap_smul_left n u v (norm_nonneg _)]
        change ‖x‖ ^ (2 * n) * overlap n u v * Real.exp (-(‖x‖ ^ 2 * a)) = _
        rw [mul_comm (‖x‖ ^ 2) a, mul_assoc, mul_left_comm (‖x‖ ^ (2 * n))]
      _ = _ := by
        rw [lintegral_const_mul _ (radial_continuous n a).measurable.ennreal_ofReal,
          radial_scale n (hA U), ← mul_assoc, ← ENNReal.ofReal_mul hnon]
  simp_rw [H]
  apply lintegral_mul_const
  apply Measurable.ennreal_ofReal
  have hc := continuous_haarDirection hι
  have ha : Measurable (fun U => qform A (haarDirection hι U)) :=
    (continuous_qform A).measurable.comp hc.measurable
  have ho : Measurable (fun U => overlap n u (haarDirection hι U)) := by
    unfold overlap
    exact ((hc.inner continuous_const).norm.pow _).measurable
  exact ho.mul (ha.pow_const _).inv


open scoped Matrix.Norms.L2Operator in
private theorem resolvent_sqrt {D : ℕ} (hD : 0 < D) (O : Matrix (Fin D) (Fin D) ℂ)
    (hO : O.PosSemidef) (hOn : opNorm O ≤ 1) (s : ℝ) (hs : |s| < 1) :
    ∃ B : Matrix (Fin D) (Fin D) ℂ,
      B.IsHermitian ∧ B.det ≠ 0 ∧ B * B = 1 - (s : ℂ) • O := by
  let _ : NeZero D := ⟨hD.ne'⟩
  let l := hO.isHermitian.eigenvalues
  let S := Unitary.conjStarAlgAut ℂ _ hO.isHermitian.eigenvectorUnitary
  let a (i : Fin D) := 1 - s * l i
  have ha i : 0 < a i := by
    have hmem : (l i : ℂ) ∈ spectrum ℂ O := by
      rw [hO.isHermitian.spectrum_eq_image_range]
      exact ⟨l i, ⟨i, rfl⟩, rfl⟩
    have hnorm := spectrum.norm_le_norm_of_mem hmem
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hO.eigenvalues_nonneg i)] at hnorm
    have hupper := hnorm.trans hOn
    have habs : |s * l i| ≤ |s| := by
      rw [abs_mul, abs_of_nonneg (hO.eigenvalues_nonneg i)]
      exact mul_le_of_le_one_right (abs_nonneg _) hupper
    dsimp [a]
    linarith [le_abs_self (s * l i)]
  let b (i : Fin D) : ℂ := (Real.sqrt (a i) : ℝ)
  let B := S (diagonal b)
  have hB : B.IsHermitian := by
    apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
    change star (S (diagonal b)) = S (diagonal b)
    rw [← map_star]
    congr 1
    change (diagonal b)ᴴ = _
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hb i : b i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha i)).ne'
  have hdet : B.det ≠ 0 := by
    dsimp [B, S]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← Unitary.coe_star]
    have hU (U : Matrix.unitaryGroup (Fin D) ℂ) : (U : Matrix (Fin D) (Fin D) ℂ).det ≠ 0 := by
      have h := congrArg Matrix.det (Unitary.coe_star_mul_self U)
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact (mul_ne_zero_iff.mp (h ▸ one_ne_zero)).2
    exact mul_ne_zero (mul_ne_zero (hU _) (Finset.prod_ne_zero_iff.mpr fun i _ => hb i)) (hU _)
  refine ⟨B, hB, hdet, ?_⟩
  have hO' : O = S (diagonal fun i => (l i : ℂ)) := hO.isHermitian.spectral_theorem
  change S (diagonal b) * S (diagonal b) = _
  rw [hO', ← map_mul, Matrix.diagonal_mul_diagonal, ← map_one S, ← map_smul S, ← map_sub]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, b]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha i).le]
    simp [a]
  · simp [hij, Matrix.smul_apply]

private theorem sq_qform {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (x : E ι) : qform (B * B) x = ‖B.toEuclideanLin x‖ ^ 2 := by
  rw [← qform_one (B.toEuclideanLin x)]
  unfold qform expect
  rw [one_mulVec]
  change (star x.ofLp ⬝ᵥ (B * B) *ᵥ x).re = (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re
  rw [star_mulVec, hB.eq, ← dotProduct_mulVec, mulVec_mulVec]

private theorem sq_det_re {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hB : B.IsHermitian) : (B * B).det.re = ‖B.det‖ ^ 2 := by
  have h : (B * B).det = B.det * conj B.det := by
    change _ = B.det * star B.det
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hB.eq]
  rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem sq_inv {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hdet : B.det ≠ 0) : (B * B)⁻¹ = B⁻¹ * B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B B⁻¹ B⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]

private theorem qform_sub_smul {ι : Type} [Fintype ι] [DecidableEq ι] {O : Matrix ι ι ℂ}
    (s : ℝ) (x : E ι) : qform (1 - (s : ℂ) • O) x = ‖x‖ ^ 2 - s * qform O x := by
  unfold qform expect
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re]
  change qform 1 x - ((s : ℂ) * (star x.ofLp ⬝ᵥ O *ᵥ x)).re = _
  rw [qform_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem expect_eq_rtr_pure {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    expect A u = rtr (A * MixedCloning.Optimal.pure u) := by
  unfold expect rtr Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, MixedCloning.Optimal.pure, Matrix.mulVec, Pi.star_apply,
    Complex.star_def, dotProduct, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a)
    (U : Matrix.unitaryGroup (Fin (Fintype.card a)) ℂ) : a → ℂ :=
  fun x => (U : Matrix (Fin (Fintype.card a)) (Fin (Fintype.card a)) ℂ) (Fintype.equivFin a x) ⟨0, h⟩

private theorem continuous_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    Continuous (firstColumn h) :=
  continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _

private theorem unifPure_eq_map_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    unifPure a = (haar (Fintype.card a)).map (firstColumn h) := by
  rw [unifPure, dif_pos h]
  congr 1
  funext U x
  simp [firstColumn, Matrix.col]

private theorem continuous_hayashiWeight {X a : Type} [TopologicalSpace X] [Fintype a]
    (n : ℕ) {u v : X → a → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => hayashiWeight n (u x) (v x)) := by
  unfold hayashiWeight
  exact continuous_const.mul ((hv.star.dotProduct hu).norm.pow _)

private theorem overlap_pow_expand {a : Type} [Fintype a] (n : ℕ) (u v : a → ℂ) :
    (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i : Fin n → a, ∑ j : Fin n → a,
        (∏ t, u (j t) * conj (u (i t))) * tensorPower n (MixedCloning.Optimal.pure v) i j := by
  have hnorm : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ((star v ⬝ᵥ u) * conj (star v ⬝ᵥ u)) ^ n := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
  rw [hnorm, mul_pow]
  have T (f : a → ℂ) : (∑ x, f x) ^ n = ∑ i : Fin n → a, ∏ t, f (i t) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin n) x => f x))
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
  rw [T, T, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  change _ = (∏ t, u (j t) * conj (u (i t))) * ∏ t, v (i t) * conj (v (j t))
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

private theorem column_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) = 1 := by
  classical
  have hu' : ∑ x, u x * conj (u x) = 1 := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have H (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) =
        ∏ t, u (i t) * conj (u (i t)) := by
    rw [Finset.sum_eq_single (i ∘ π)]
    · have hπ : i = (i ∘ π) ∘ π.symm := by ext t; simp
      unfold permMatrix
      rw [if_pos hπ, mul_one]
      simp only [Function.comp_apply, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp π (fun t => u (i t))]
    · intro j _ hj
      have h : i ≠ j ∘ π.symm := fun h => hj (by rw [h]; ext t; simp)
      simp [permMatrix, h]
    · simp
  simp_rw [H]
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => u x * conj (u x)), hu', Finset.prod_const_one]

private theorem weight_normalizer {d n : ℕ} (hd : 0 < d) :
    (symDimension d n : ℂ) * (1 / (∏ j : Fin n, (d + (j : ℕ) : ℂ))) * n.factorial = 1 := by
  have hprod : (∏ j : Fin n, (d + (j : ℕ) : ℂ)) = ↑(d.ascFactorial n) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    push_cast
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ => (d : ℂ) + (j : ℂ)) n
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul]
  simp only [symDimension, Nat.add_comm n d]
  have hchoose : 0 < (d + n - 1).choose n := Nat.choose_pos (by omega)
  have hcn : ((d + n - 1).choose n : ℂ) ≠ 0 := by exact_mod_cast hchoose.ne'
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp





private theorem moment_overlap {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u)
    (hint : ∀ i j : Fin n → a,
      Integrable (fun v => tensorPower n (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin n → a,
      (∫ v, tensorPower n (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix n π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) ∂μ) =
      (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial := by
  classical
  let c := 1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i, ∑ j, f i j * tensorPower n (MixedCloning.Optimal.pure v) i j := overlap_pow_expand n u v
  have hi (i j : Fin n → a) : Integrable
      (fun v => f i j * tensorPower n (MixedCloning.Optimal.pure v) i j) μ := (hint _ _).const_mul _
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix n π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, permMatrix n π i j) =
      c * ∑ π, f i j * permMatrix n π i j := by rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * permMatrix n π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * permMatrix n π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * permMatrix n π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin n)) : (∑ i, ∑ j, f i j * permMatrix n π i j) = 1 :=
        column_perm_sum n u hu π
      simp only [hsumπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, c]


private theorem unitary_measure_eq (d : ℕ) :
    MixedCloning.Optimal.unitaryMeasurable d = (Subtype.instMeasurableSpace :
      MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)) := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
  have hB : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.borelSpace _
  exact hB.measurable_eq.symm

private theorem cast_probability {G : Type} {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hp : @IsProbabilityMeasure G s μ) :
    @IsProbabilityMeasure G t (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hp

private theorem cast_invariant {G : Type} [Mul G] {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hi : @Measure.IsMulLeftInvariant G s _ μ) :
    @Measure.IsMulLeftInvariant G t _ (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hi

private theorem map_cast_measure {G H : Type} [MeasurableSpace H] {s t : MeasurableSpace G}
    (h : s = t) (μ : @Measure G s) (g : G → H) :
    @Measure.map G H t _ g (cast (congrArg (fun m => @Measure G m) h) μ) =
      @Measure.map G H s _ g μ := by
  subst t
  rfl

private def normalizedHaarBasis (d : ℕ) : IncoherentPurity.Adaptive.HaarBasis d where
  law := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
    (unitary_measure_eq d)) (haar d)
  probability := cast_probability (unitary_measure_eq d) (haar d) (haarProbability d)
  invariant U := by
    have h : Measure.IsMulLeftInvariant (haar d) := by unfold haar; infer_instance
    let μ' := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
      (unitary_measure_eq d)) (haar d)
    let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
    have : Measure.IsMulLeftInvariant μ' := cast_invariant (unitary_measure_eq d) (haar d) h
    exact map_mul_left_eq_self μ' U

private theorem transportHaarMoments
    (hHaar : ∀ {d : ℕ} (_hd : 0 < d) (H : IncoherentPurity.Adaptive.HaarBasis d) (r : ℕ),
      (∀ i j, Integrable (fun v => IncoherentPurity.Adaptive.tensorPower
        (IncoherentPurity.Adaptive.outer v) r i j) (IncoherentPurity.Adaptive.pureHaar H)) ∧
      (Matrix.of fun i j => ∫ v, IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) r i j
        ∂IncoherentPurity.Adaptive.pureHaar H) =
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),
          IncoherentPurity.Adaptive.permutationOp d r π)
    {a : Type} [Fintype a] (hd : 0 < Fintype.card a) (m : ℕ) (i j : Fin m → a) :
      Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) (unifPure a) ∧
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂unifPure a) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j := by
  classical
  let D := Fintype.card a
  let e := Fintype.equivFin a
  let vMap := fun v : Fin D → ℂ => fun x : a => v (e x)
  have hvMap : Measurable vMap := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let ν := IncoherentPurity.Adaptive.pureHaar (normalizedHaarBasis D)
  have hν : unifPure a = ν.map vMap := by
    unfold ν IncoherentPurity.Adaptive.pureHaar
    rw [dif_pos hd, unifPure, dif_pos hd]
    dsimp only [normalizedHaarBasis]
    rw [map_cast_measure (unitary_measure_eq D)]
    rw [Measure.map_map hvMap]
    · congr 1
      funext U x
      simp [vMap, e, Matrix.col]
    · exact (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _).measurable
  obtain ⟨hInt, hEq⟩ := hHaar hd (normalizedHaarBasis D) m
  have hf (v : Fin D → ℂ) : tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j =
      IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) m (e ∘ i) (e ∘ j) := rfl
  have hm : Measurable (fun v : a → ℂ => tensorPower m (MixedCloning.Optimal.pure v) i j) := by
    simp only [tensorPower, MixedCloning.Optimal.pure]
    fun_prop
  rw [hν]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hvMap.aemeasurable).mpr ?_, ?_⟩
  · change Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j) ν
    simp_rw [hf]
    exact hInt (e ∘ i) (e ∘ j)
  · rw [integral_map hvMap.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hf]
    have hentry := congrFun (congrFun hEq (e ∘ i)) (e ∘ j)
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_prod, Complex.ofReal_add,
      Complex.ofReal_natCast] at hentry
    rw [hentry]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hperm : (e ∘ i) = (e ∘ j) ∘ π.symm ↔ i = j ∘ π.symm := by
      constructor
      · intro h
        funext t
        exact e.injective (congrFun h t)
      · rintro rfl
        rfl
    simp [IncoherentPurity.Adaptive.permutationOp, permMatrix, hperm]






private theorem hayashi_probability {D n : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (hu : IsUnitVec u) :
    IsProbabilityMeasure (hayashiLaw n u) := by
  let μ := unifPure (Fin D)
  let a := Fin D
  have hd : 0 < Fintype.card a := by simpa [a] using hD
  let W := fun v : a → ℂ => hayashiWeight n u v
  have hW : Continuous W := continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id
  have hnon (v : a → ℂ) : 0 ≤ W v := by unfold W hayashiWeight; positivity
  have hInt : Integrable W μ := by
    rw [show μ = (haar (Fintype.card a)).map (firstColumn hd) from unifPure_eq_map_firstColumn hd]
    apply (integrable_map_measure hW.aestronglyMeasurable (continuous_firstColumn hd).measurable.aemeasurable).mpr
    exact (hW.comp (continuous_firstColumn hd)).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have hMoment := transportHaarMoments @HKOT23.BHH.local_haar_moments hd n
  have h := moment_overlap n u hu (fun i j => (hMoment i j).1) (fun i j => (hMoment i j).2)
  have hmean : (∫ v, (W v : ℂ) ∂μ) = 1 := by
    simp only [W, hayashiWeight, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [integral_const_mul, h, ← mul_assoc]
    exact weight_normalizer hd
  have hmeanReal : (∫ v, W v ∂μ) = 1 := by
    rw [integral_complex_ofReal] at hmean
    exact_mod_cast hmean
  constructor
  unfold hayashiLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ v, ENNReal.ofReal (W v) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hnon), hmeanReal, ENNReal.ofReal_one]

private theorem overlap_eq {D : ℕ} (n : ℕ) (u v : E (Fin D)) :
    overlap n u v = ‖star v.ofLp ⬝ᵥ u.ofLp‖ ^ (2 * n) := by
  unfold overlap
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private theorem angular_mass {D n : ℕ} (hD : 0 < D) (u : E (Fin D)) (hu : ‖u‖ = 1)
    (hc : 0 < Fintype.card (Fin D)) :
    ENNReal.ofReal (symDimension D n : ℝ) *
      (∫⁻ U, ENNReal.ofReal (overlap n u (haarDirection hc U)) ∂haar (Fintype.card (Fin D))) = 1 := by
  have hu' : IsUnitVec u.ofLp := by
    unfold IsUnitVec
    rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
  have hprob := hayashi_probability (n := n) hD u.ofLp hu'
  have hmass := hprob.measure_univ
  unfold hayashiLaw at hmass
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, haarDirection_map hc] at hmass
  have hfun : Measurable (fun v => ENNReal.ofReal (hayashiWeight n u.ofLp v)) :=
    (continuous_hayashiWeight n continuous_const continuous_id).measurable.ennreal_ofReal
  have hdir : Measurable (fun U => (haarDirection hc U).ofLp) :=
    ((EuclideanSpace.equiv _ ℂ).continuous.comp (continuous_haarDirection hc)).measurable
  rw [lintegral_map hfun hdir] at hmass
  have h (U : Matrix.unitaryGroup (Fin (Fintype.card (Fin D))) ℂ) :
      ENNReal.ofReal (hayashiWeight n u.ofLp (haarDirection hc U).ofLp) =
        ENNReal.ofReal (symDimension D n : ℝ) * ENNReal.ofReal (overlap n u (haarDirection hc U)) := by
    rw [overlap_eq, ← ENNReal.ofReal_mul (by positivity)]
    simp [hayashiWeight]
  simp_rw [h] at hmass
  rw [lintegral_const_mul] at hmass
  · exact hmass
  · unfold overlap
    exact ((((continuous_haarDirection hc).inner continuous_const).norm.pow _).measurable.ennreal_ofReal)

private theorem gaussian_isotropic {D n : ℕ} (hD : 0 < D) (hn : 0 < n) (w : E (Fin D)) :
    ENNReal.ofReal (symDimension D n : ℝ) * gaussianIntegral n 1 w =
      ENNReal.ofReal (‖w‖ ^ (2 * n)) * (∫⁻ x : E (Fin D), ENNReal.ofReal (radial n 1 x)) := by
  have hc : 0 < Fintype.card (Fin D) := by simpa using hD
  have ha U : 0 < qform 1 (haarDirection hc U) := by rw [qform_one, haarDirection_norm]; norm_num
  rw [gaussian_angular hc n 1 w ha]
  simp only [qform_one, haarDirection_norm, one_pow, inv_one, mul_one]
  rw [← mul_assoc]
  congr 1
  by_cases hw : w = 0
  · subst w
    simp [overlap, (show 2 * n ≠ 0 by omega)]
  let u : E (Fin D) := ‖w‖⁻¹ • w
  have hnw := norm_ne_zero_iff.mpr hw
  have hnw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnw]
  have heq : w = ‖w‖ • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hnw, one_smul]
  have heq' (x : E (Fin D)) : overlap n w x = ‖w‖ ^ (2 * n) * overlap n u x := by
    conv_lhs => rw [heq]
    unfold overlap
    rw [← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
  simp_rw [heq', ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
  rw [lintegral_const_mul, mul_left_comm, angular_mass hD u hu hc, mul_one]
  unfold overlap
  exact ((((continuous_haarDirection hc).inner continuous_const).norm.pow _).measurable.ennreal_ofReal)

private theorem zlaplace_angular {D n : ℕ} (hD : 0 < D) (hn : 0 < n)
    (O : Matrix (Fin D) (Fin D) ℂ) (u : E (Fin D)) (hu : IsUnitVec u.ofLp) (t : ℝ)
    (hc : 0 < Fintype.card (Fin D))
    (hA : ∀ U, 0 < qform (1 - (↑(t / (n : ℝ)) : ℂ) • O) (haarDirection hc U)) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂zLaw D n O u.ofLp) =
      ENNReal.ofReal (symDimension D n : ℝ) *
        ∫⁻ U, ENNReal.ofReal (overlap n u (haarDirection hc U) *
          ((qform (1 - (↑(t / (n : ℝ)) : ℂ) • O) (haarDirection hc U)) ^
            (n + Fintype.card (Fin D)))⁻¹) ∂haar (Fintype.card (Fin D)) := by
  let m := n + D
  let r : ℝ := n + D
  have hm : 0 < m := by dsimp [m]; omega
  have hmr : (m : ℝ) = r := by simp [m, r]
  have hr : 0 < r := hmr ▸ Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let γ := gammaMeasure r r
  let μ := hayashiLaw n u.ofLp
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hr hr
  have : IsProbabilityMeasure μ := hayashi_probability hD u.ofLp hu
  let Y (v : Fin D → ℂ) := (r / n) * rtr (O * MixedCloning.Optimal.pure v)
  have hY : Measurable Y := by
    unfold Y
    apply Measurable.const_mul
    apply Complex.continuous_re.measurable.comp
    exact (continuous_const.matrix_mul (continuous_matrix fun i j => by
      simp only [MixedCloning.Optimal.pure]; fun_prop)).matrix_trace.measurable
  have hprod : γ.prod (μ.map Y) = (γ.prod μ).map (Prod.map id Y) :=
    (by simpa using (Measure.map_prod_map γ μ measurable_id hY))
  let F (p : ℝ × (Fin D → ℂ)) := ENNReal.ofReal (Real.exp (t * (p.1 * Y p.2)))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have he : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (t * z))) := by fun_prop
  change (∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂(γ.prod (μ.map Y)).map (fun p => p.1 * p.2)) = _
  rw [lintegral_map he (by fun_prop), hprod, lintegral_map (by fun_prop) (measurable_id.prodMap hY)]
  change (∫⁻ p, F p ∂γ.prod μ) = _
  rw [lintegral_prod_symm' F hF]
  have hL : Measurable (fun v => ∫⁻ x, F (x, v) ∂γ) := hF.lintegral_prod_left'
  have hW : Measurable (fun v => ENNReal.ofReal (hayashiWeight n u.ofLp v)) :=
    (continuous_hayashiWeight n continuous_const continuous_id).measurable.ennreal_ofReal
  change (∫⁻ v, (∫⁻ x, F (x,v) ∂γ) ∂(unifPure (Fin D)).withDensity _) = _
  have hdir : Measurable (fun U => (haarDirection hc U).ofLp) :=
    ((EuclideanSpace.equiv _ ℂ).continuous.comp (continuous_haarDirection hc)).measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hL, haarDirection_map hc]
  rw [lintegral_map (hW.mul hL) hdir]
  rw [← lintegral_const_mul]
  · apply lintegral_congr
    intro U
    let v := haarDirection hc U
    let b := (t * Y v.ofLp)
    let a := qform (1 - (↑(t / (n : ℝ)) : ℂ) • O) v
    have hq : r * a = r - b := by
      unfold a b Y
      rw [qform_sub_smul, haarDirection_norm, qform, expect_eq_rtr_pure]
      ring
    have hb : b < r := by linarith [mul_pos hr (hA U)]
    have harr : r / (r - b) = a⁻¹ := by
      rw [← hq, div_mul_eq_div_div, div_self hr.ne', one_div]
    change ENNReal.ofReal (hayashiWeight n u.ofLp v.ofLp) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (t * (x * Y v.ofLp))) ∂γ) = _
    simp_rw [show ∀ x : ℝ, t * (x * Y v.ofLp) = b * x by intro x; dsimp [b]; ring]
    change (ENNReal.ofReal (hayashiWeight n u.ofLp v.ofLp) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (b * x)) ∂gammaMeasure r r)) = _
    rw [← hmr, gamma_laplace m m b hm (hmr.symm ▸ hr) (hmr.symm ▸ hb), hmr, harr, inv_pow, Fintype.card_fin,
      ← ENNReal.ofReal_mul (show 0 ≤ hayashiWeight n u.ofLp v.ofLp by unfold hayashiWeight; positivity),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (symDimension D n))]
    congr 1
    rw [overlap_eq, hayashiWeight, Fintype.card_fin, mul_assoc]
  · refine Measurable.ennreal_ofReal ?_
    have ha := (continuous_qform (1 - ((t / (n : ℝ) : ℝ) : ℂ) • O)).comp (continuous_haarDirection hc)
    unfold overlap
    exact ((((continuous_haarDirection hc).inner continuous_const).norm.pow _).measurable.mul
      ((ha.measurable.pow_const _).inv))

end SpecBeyondKW.Lemma43

open SpecBeyondKW.Lemma43

open SpecBeyondKW

set_option maxHeartbeats 900000 in
private theorem SpecBeyondKW.lemma_4_3 (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ) (hu : IsUnitVec u)
    (O : Matrix (Fin D) (Fin D) ℂ) (hO : O.PosSemidef) (hOn : opNorm O ≤ 1) (t : ℝ)
    (ht : |t| < n) :
    Integrable (fun z : ℝ => Real.exp (t * z)) (zLaw D n O u) ∧
      ∫ z, Real.exp (t * z) ∂(zLaw D n O u) =
        ((1 - ((t / n : ℝ) : ℂ) • O).det.re)⁻¹ *
          ((star u ⬝ᵥ ((1 - ((t / n : ℝ) : ℂ) • O)⁻¹ *ᵥ u)).re) ^ n := by
  let v : E (Fin D) := (EuclideanSpace.equiv (Fin D) ℂ).symm u
  let s : ℝ := t / n
  have hv : IsUnitVec v.ofLp := hu
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : |s| < 1 := by
    rw [show s = t / (n : ℝ) from rfl, abs_div, abs_of_pos hn', div_lt_one hn']
    exact ht
  let A := 1 - (s : ℂ) • O
  obtain ⟨B, hB, hdet, hBA⟩ := resolvent_sqrt hD O hO hOn s hs
  change B * B = A at hBA
  let w := B⁻¹.toEuclideanLin v
  have hdet' : 0 < A.det.re := by
    rw [← hBA, sq_det_re hB]
    exact pow_pos (norm_pos_iff.mpr hdet) _
  have hq : qform A⁻¹ v = ‖w‖ ^ 2 := by
    rw [← hBA, sq_inv hdet, sq_qform hB.inv]
  have hc : 0 < Fintype.card (Fin D) := by simpa using hD
  have hA U : 0 < qform A (haarDirection hc U) := by
    rw [← hBA, sq_qform hB]
    apply pow_pos (norm_pos_iff.mpr _) _
    intro hz
    have hz' : B *ᵥ (haarDirection hc U).ofLp = 0 := congrArg WithLp.ofLp hz
    have hinv := congrArg (B⁻¹ *ᵥ ·) hz'
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec, mulVec_zero] at hinv
    have : haarDirection hc U = 0 := (EuclideanSpace.equiv (Fin D) ℂ).injective hinv
    have := haarDirection_norm hc U
    rw [‹haarDirection hc U = 0›, norm_zero] at this
    exact zero_ne_one this
  let C := ∫⁻ x : E (Fin D), ENNReal.ofReal (radial n 1 x)
  have hCfin : C ≠ ∞ := by
    have hi := (radial_integrable (ι := Fin D) n).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (radial_nonneg n 1))] at hi
    exact hi.ne
  have hCpos : C ≠ 0 := by
    obtain ⟨U⟩ : Nonempty (Matrix.unitaryGroup (Fin (Fintype.card (Fin D))) ℂ) := ⟨1⟩
    have hpos := integral_pos_of_integrable_nonneg_nonzero
      (x := haarDirection hc U) (radial_continuous n 1) (radial_integrable n) (radial_nonneg n 1)
      (by unfold radial; rw [haarDirection_norm]; positivity)
    have hL := ofReal_integral_eq_lintegral_ofReal (radial_integrable (ι := Fin D) n)
      (ae_of_all _ (radial_nonneg n 1))
    exact (hL ▸ ENNReal.ofReal_pos.mpr hpos).ne'
  let L := ∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂zLaw D n O u
  have hlap : L * C = ENNReal.ofReal (symDimension D n : ℝ) * gaussianIntegral n A v := by
    rw [gaussian_angular hc n A v hA, ← mul_assoc]
    congr 1
    exact zlaplace_angular hD hn O v hv t hc hA
  have hL : L = ENNReal.ofReal ((A.det.re)⁻¹ * (qform A⁻¹ v) ^ n) := by
    apply (ENNReal.mul_left_inj hCpos hCfin).mp
    have hJ : gaussianIntegral n A v =
        (ENNReal.ofReal (‖B.det‖ ^ 2))⁻¹ * gaussianIntegral n 1 w :=
      hBA ▸ gaussian_change n B hB hdet v
    have hdetA : A.det.re = ‖B.det‖ ^ 2 := hBA ▸ sq_det_re hB
    rw [hlap, hJ, mul_left_comm, gaussian_isotropic hD hn w, ← mul_assoc, hdetA]
    change _ = ENNReal.ofReal ((‖B.det‖ ^ 2)⁻¹ * qform A⁻¹ v ^ n) * C
    rw [pow_mul ‖w‖ 2 n, ← hq, ← ENNReal.ofReal_inv_of_pos (pow_pos (norm_pos_iff.mpr hdet) _),
      ← ENNReal.ofReal_mul (by positivity)]
  have hint : Integrable (fun z : ℝ => Real.exp (t * z)) (zLaw D n O u) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    change L < ∞
    rw [hL]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hreal := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (Real.exp_pos (t * z)).le)
    hint.aestronglyMeasurable
  change (∫ z, Real.exp (t * z) ∂zLaw D n O u) = (A.det.re)⁻¹ * (qform A⁻¹ v) ^ n
  rw [hreal, show (∫⁻ a, ENNReal.ofReal (Real.exp (t * a)) ∂zLaw D n O u) = L from rfl, hL,
    ENNReal.toReal_ofReal (by rw [hq]; positivity)]

end

noncomputable section
open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace SpecBeyondKW.Lemma46

private theorem affine_inv_bound {s l : ℝ} (hs : |s| < 1) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - s * l ∧ (1 - s * l)⁻¹ ≤ 1 + s * l + (s ^ 2 / (1 - |s|)) * l ^ 2 := by
  have habs : |s * l| ≤ |s| := by
    rw [abs_mul, abs_of_nonneg hl.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hl.2
  have hden : 0 < 1 - s * l := by linarith [le_abs_self (s * l)]
  have hsa : 0 < 1 - |s| := by linarith
  have hden' : 1 - |s| ≤ 1 - s * l := by linarith [le_abs_self (s * l)]
  refine ⟨hden, ?_⟩
  calc
    (1 - s * l)⁻¹ = 1 + s * l + ((s * l) ^ 2) * (1 - s * l)⁻¹ := by field_simp; ring
    _ ≤ 1 + s * l + ((s * l) ^ 2) * (1 - |s|)⁻¹ := by
      gcongr
    _ = _ := by ring

private theorem scalar_mgf_bound {ι : Type} [Fintype ι] (s : ℝ) (hs : |s| < 1)
    (l w : ι → ℝ) (hl : ∀ i, l i ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (n : ℕ) :
    (∏ i, (1 - s * l i))⁻¹ * (∑ i, w i * (1 - s * l i)⁻¹) ^ n *
      ((∏ i, (1 - (-s) * l i))⁻¹ * (∑ i, w i * (1 - (-s) * l i)⁻¹) ^ n) ≤
    Real.exp (s ^ 2 / (1 - |s|) * ((∑ i, l i ^ 2) + 2 * n * (∑ i, w i * l i ^ 2))) := by
  let c := s ^ 2 / (1 - |s|)
  let b := ∑ i, w i * l i ^ 2
  have hs' : |-s| < 1 := by simpa using hs
  have hp i := (affine_inv_bound hs (hl i)).1
  have hm i := (affine_inv_bound hs' (hl i)).1
  have hdet : (∏ i, (1 - s * l i))⁻¹ * (∏ i, (1 - (-s) * l i))⁻¹ ≤
      Real.exp (c * ∑ i, l i ^ 2) := by
    rw [← mul_inv, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i _; exact inv_nonneg.mpr (mul_nonneg (hp i).le (hm i).le)
    · intro i _
      have hnon : 0 ≤ (s * l i)^2 := sq_nonneg _
      have hprod : (1 - s * l i) * (1 - (-s) * l i) = 1 - (s * l i)^2 := by ring
      have hden : 0 < 1 - (s * l i)^2 := hprod ▸ mul_pos (hp i) (hm i)
      have hden' : 0 < 1 - |s| := by linarith
      have habs : |s * l i| ≤ |s| := by
        rw [abs_mul, abs_of_nonneg (hl i).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hl i).2
      have hsq : (s * l i)^2 ≤ |s| := by
        rw [← sq_abs]
        nlinarith [mul_nonneg (abs_nonneg (s * l i)) (show 0 ≤ 1 - |s * l i| by linarith)]
      rw [hprod]
      calc
        (1 - (s * l i)^2)⁻¹ = 1 + (s * l i)^2 / (1 - (s * l i)^2) := by rw [one_add_div hden.ne', ← one_div]; congr 1; ring
        _ ≤ 1 + (s * l i)^2 / (1 - |s|) := by gcongr
        _ ≤ Real.exp (c * l i ^ 2) := by
          convert Real.add_one_le_exp (c * l i ^ 2) using 1; dsimp [c]; ring
  let x (a : ℝ) := ∑ i, w i * (1 - a * l i)⁻¹
  have hx a (ha : |a| < 1) : 0 ≤ x a :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (inv_nonneg.mpr (affine_inv_bound ha (hl i)).1.le)
  have hlinear a (ha : |a| < 1) : x a ≤ 1 + a * (∑ i, w i * l i) + a ^ 2 / (1 - |a|) * b := by
    calc
      x a ≤ ∑ i, w i * (1 + a * l i + (a ^ 2 / (1 - |a|)) * l i ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (affine_inv_bound ha (hl i)).2 (hw i)
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_one, hsum, b, Finset.mul_sum]
        congr 1
        · congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        · exact Finset.sum_congr rfl fun i _ => by ring
  have hminus : x (-s) ≤ 1 - s * (∑ i, w i * l i) + c * b := by
    simpa [c, abs_neg, neg_sq, neg_mul, sub_eq_add_neg] using hlinear (-s) hs'
  have hplus : x s ≤ 1 + s * (∑ i, w i * l i) + c * b := hlinear s hs
  have hquad : x s * x (-s) ≤ Real.exp (2 * (c * b)) := by
    calc
      x s * x (-s) ≤ (1 + s * (∑ i, w i * l i) + c * b) *
          (1 - s * (∑ i, w i * l i) + c * b) :=
        mul_le_mul hplus hminus (hx _ hs') ((hx _ hs).trans hplus)
      _ ≤ (1 + c * b)^2 := by nlinarith [sq_nonneg (s * ∑ i, w i * l i)]
      _ ≤ (Real.exp (c * b))^2 := by
        apply pow_le_pow_left₀ _ (by simpa [add_comm] using Real.add_one_le_exp (c * b)) _
        have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
        have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
        linarith [mul_nonneg hc hb]
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  change _ * x s ^ n * (_ * x (-s) ^ n) ≤ _
  calc
    _ = ((∏ i, (1 - s * l i))⁻¹ * (∏ i, (1 - (-s) * l i))⁻¹) * (x s * x (-s))^n := by rw [mul_pow]; ring
    _ ≤ Real.exp (c * ∑ i, l i ^ 2) * Real.exp (2 * (c * b)) ^ n := by
      exact mul_le_mul hdet (pow_le_pow_left₀ (mul_nonneg (hx _ hs) (hx _ hs')) hquad _) (pow_nonneg (mul_nonneg (hx _ hs) (hx _ hs')) _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; change _ = c * (_ + 2 * ↑n * b); ring

private theorem spectral_sums {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (a : ι → ℝ) (u : ι → ℂ) :
    let A := Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => (a i : ℂ))
    let v := (star (U : Matrix ι ι ℂ)) *ᵥ u
    A.det.re = ∏ i, a i ∧ rtr A = ∑ i, a i ∧
      (star u ⬝ᵥ (A *ᵥ u)).re = ∑ i, ‖v i‖ ^ 2 * a i := by
  dsimp only
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  let V : Matrix ι ι ℂ := U
  change (V * diagonal (fun i => (a i : ℂ)) * star V).det.re = _ ∧
    rtr (V * diagonal (fun i => (a i : ℂ)) * star V) = _ ∧ _
  have hV : star V * V = 1 := Unitary.coe_star_mul_self U
  have hd : (star V).det * V.det = 1 := by rw [← Matrix.det_mul, hV, Matrix.det_one]
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ (star V).det, ← mul_assoc, hd, one_mul,
      Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  constructor
  · unfold rtr
    rw [Matrix.trace_mul_comm, ← mul_assoc, hV, one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  · change (star u ⬝ᵥ ((V * diagonal (fun i => (a i : ℂ)) * star V) *ᵥ u)).re = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    rw [show star u ᵥ* V = star (star V *ᵥ u) by
      rw [Matrix.star_mulVec]
      change _ = star u ᵥ* star (star V)
      rw [star_star]]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Matrix.mulVec_diagonal, Complex.star_def]
    change (∑ i, (conj ((star V *ᵥ u) i) * ((a i : ℂ) * (star V *ᵥ u) i)).re) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_comm (conj ((star V *ᵥ u) i)) (↑(a i)), mul_assoc,
      mul_comm (conj ((star V *ᵥ u) i)) ((star V *ᵥ u) i), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm, Unitary.coe_star]

private theorem rtr_pure_eq_expect {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    rtr (A * MixedCloning.Optimal.pure u) = (star u ⬝ᵥ (A *ᵥ u)).re := by
  unfold rtr Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, MixedCloning.Optimal.pure, Matrix.mulVec, Pi.star_apply, Complex.star_def, dotProduct, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem spectral_inv {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (a : ι → ℝ) (ha : ∀ i, a i ≠ 0) :
    (Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => (a i : ℂ)))⁻¹ =
      Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => ((a i)⁻¹ : ℝ)) := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, ← map_one (Unitary.conjStarAlgAut ℂ _ U), Matrix.diagonal_mul_diagonal]
  congr 1
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  simp [Complex.ofReal_inv, ha i]

private theorem quadratic_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (u : ι → ℂ) (hu : IsUnitVec u) :
    ∑ i, ‖((star (U : Matrix ι ι ℂ)) *ᵥ u) i‖ ^ 2 = 1 := by
  have h := (spectral_sums U (fun _ => 1) u).2.2
  have hone : diagonal (fun _ : ι => (↑(1 : ℝ) : ℂ)) = 1 := by simp
  rw [hone, map_one, one_mulVec] at h
  simp only [mul_one] at h
  rw [← h]
  unfold IsUnitVec at hu
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
  simp_rw [mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact hu

end SpecBeyondKW.Lemma46

open SpecBeyondKW.Lemma46

open SpecBeyondKW

set_option maxHeartbeats 500000 in
private theorem SpecBeyondKW.lemma_4_6 (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ) (hu : IsUnitVec u)
    (O : Matrix (Fin D) (Fin D) ℂ) (hO : O.PosSemidef) (hOn : opNorm O ≤ 1) (t : ℝ)
    (ht : |t| < n) :
    Integrable (fun p : ℝ × ℝ => Real.exp (t * (p.1 - p.2)))
        ((zLaw D n O u).prod (zLaw D n O u)) ∧
      ∫ p, Real.exp (t * (p.1 - p.2)) ∂((zLaw D n O u).prod (zLaw D n O u)) ≤
        Real.exp ((t ^ 2 / (n : ℝ) ^ 2) / (1 - |t| / n) *
          (rtr (O * O) + 2 * n * rtr (O * O * MixedCloning.Optimal.pure u))) := by
  let _ : NeZero D := ⟨Nat.ne_of_gt hD⟩
  have ht' : |-t| < n := by simpa using ht
  have hzfin : IsFiniteMeasure (zLaw D n O u) := by
    have hzero := (lemma_4_3 D n hD hn u hu O hO hOn 0 (by simpa using (Nat.cast_pos.mpr hn : (0 : ℝ) < n))).1
    exact (integrable_const_iff_isFiniteMeasure (show (1 : ℝ) ≠ 0 by norm_num)).mp (by simpa using hzero)
  obtain ⟨hp, hpm⟩ := lemma_4_3 D n hD hn u hu O hO hOn t ht
  obtain ⟨hm, hmm⟩ := lemma_4_3 D n hD hn u hu O hO hOn (-t) ht'
  have hmul (p : ℝ × ℝ) : Real.exp (t * (p.1 - p.2)) = Real.exp (t * p.1) * Real.exp (-t * p.2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hmul]
  refine ⟨hp.mul_prod hm, ?_⟩
  rw [integral_prod_mul (fun z : ℝ => Real.exp (t * z)) (fun z : ℝ => Real.exp (-t * z)), hpm, hmm]
  let U := hO.isHermitian.eigenvectorUnitary
  let l := hO.isHermitian.eigenvalues
  let w (i : Fin D) := ‖((star (U : Matrix (Fin D) (Fin D) ℂ)) *ᵥ u) i‖ ^ 2
  let S := Unitary.conjStarAlgAut ℂ _ U
  have hO' : O = S (diagonal fun i => (l i : ℂ)) := hO.isHermitian.spectral_theorem
  have hl i : l i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨hO.eigenvalues_nonneg i, ?_⟩
    have hmem : (l i : ℂ) ∈ spectrum ℂ O := by
      rw [hO.isHermitian.spectrum_eq_image_range]
      exact ⟨l i, ⟨i, rfl⟩, rfl⟩
    have hnorm := spectrum.norm_le_norm_of_mem hmem
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hO.eigenvalues_nonneg i)] at hnorm
    exact hnorm.trans hOn
  have hspectral (a : ℝ) : 1 - (a : ℂ) • O = S (diagonal fun i => ((1 - a * l i : ℝ) : ℂ)) := by
    rw [hO', ← map_one S, ← map_smul S, ← map_sub]
    congr 1
    ext i j
    by_cases h : i = j
    · subst j; simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, h]
  have hres (a : ℝ) (ha : |a| < 1) :
      ((1 - (a : ℂ) • O).det.re)⁻¹ *
        ((star u ⬝ᵥ ((1 - (a : ℂ) • O)⁻¹ *ᵥ u)).re) ^ n =
      (∏ i, (1 - a * l i))⁻¹ * (∑ i, w i * (1 - a * l i)⁻¹) ^ n := by
    rw [hspectral a, (spectral_sums U (fun i => 1 - a * l i) u).1]
    change _ * ((star u ⬝ᵥ ((Unitary.conjStarAlgAut ℂ _ U _)⁻¹ *ᵥ u)).re) ^ n = _
    rw [spectral_inv U _ (fun i => (affine_inv_bound ha (hl i)).1.ne'),
      (spectral_sums U (fun i => (1 - a * l i)⁻¹) u).2.2]
  have hsq : O * O = S (diagonal fun i => ((l i ^ 2 : ℝ) : ℂ)) := by
    rw [hO', ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [pow_two]
  have htrace := (spectral_sums U (fun i => l i ^ 2) u).2.1
  have hquad := (spectral_sums U (fun i => l i ^ 2) u).2.2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : ℝ := t / n
  have ha : |a| < 1 := by rw [abs_div, abs_of_pos hn', div_lt_one hn']; exact ht
  have ha' : |-a| < 1 := by simpa using ha
  rw [show (-t / (n : ℝ)) = -a by simp [a, neg_div], hres a ha, hres (-a) ha']
  rw [rtr_pure_eq_expect, hsq]
  change _ ≤ Real.exp (_ * (rtr (Unitary.conjStarAlgAut ℂ _ U _) +
    2 * ↑n * (star u ⬝ᵥ ((Unitary.conjStarAlgAut ℂ _ U _) *ᵥ u)).re))
  rw [htrace, hquad]
  have hcoef : a ^ 2 / (1 - |a|) = (t ^ 2 / (n : ℝ) ^ 2) / (1 - |t| / n) := by
    rw [show a = t / (n : ℝ) from rfl, div_pow, abs_div, abs_of_pos hn']
  rw [← hcoef]
  exact scalar_mgf_bound a ha l w hl (fun _ => sq_nonneg _) (quadratic_unitary U u hu) n

end

noncomputable section
open Matrix MeasureTheory ProbabilityTheory MixedCloning.Optimal Set Equiv
open scoped Matrix MatrixOrder CFC Matrix.Norms.L2Operator ComplexConjugate ComplexOrder ENNReal
namespace SpecBeyondKW.Proposition41

private def firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a)
    (U : Matrix.unitaryGroup (Fin (Fintype.card a)) ℂ) : a → ℂ :=
  fun x => (U : Matrix (Fin (Fintype.card a)) (Fin (Fintype.card a)) ℂ) (Fintype.equivFin a x) ⟨0, h⟩

private theorem continuous_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    Continuous (firstColumn h) :=
  continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _

private theorem unifPure_eq_map_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    unifPure a = (haar (Fintype.card a)).map (firstColumn h) := by
  rw [unifPure, dif_pos h]
  congr 1
  funext U x
  simp [firstColumn, Matrix.col]

private theorem continuous_hayashiWeight {X a : Type} [TopologicalSpace X] [Fintype a]
    (n : ℕ) {u v : X → a → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => hayashiWeight n (u x) (v x)) := by
  unfold hayashiWeight
  exact continuous_const.mul ((hv.star.dotProduct hu).norm.pow _)

private theorem continuous_gpsEst_entry {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (x y : a) : Continuous (fun v : a → ℂ => gpsEst n v x y) := by
  simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
  fun_prop

private theorem weighted_gps_integrable {a : Type} [Fintype a] [DecidableEq a]
    (h : 0 < Fintype.card a) (n : ℕ) (u : a → ℂ) (x y : a) :
    Integrable (fun v => (hayashiWeight n u v : ℂ) * gpsEst n v x y) (unifPure a) := by
  rw [unifPure_eq_map_firstColumn h]
  have hc := (Complex.continuous_ofReal.comp (continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id)).mul
    (continuous_gpsEst_entry n x y)
  apply (integrable_map_measure hc.aestronglyMeasurable (continuous_firstColumn h).measurable.aemeasurable).mpr
  exact (hc.comp (continuous_firstColumn h)).integrable_of_hasCompactSupport isClosed_closure.isCompact


private theorem overlap_pow_expand {a : Type} [Fintype a] (n : ℕ) (u v : a → ℂ) :
    (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i : Fin n → a, ∑ j : Fin n → a,
        (∏ t, u (j t) * conj (u (i t))) * tensorPower n (MixedCloning.Optimal.pure v) i j := by
  have hnorm : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ((star v ⬝ᵥ u) * conj (star v ⬝ᵥ u)) ^ n := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
  rw [hnorm, mul_pow]
  have T (f : a → ℂ) : (∑ x, f x) ^ n = ∑ i : Fin n → a, ∏ t, f (i t) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin n) x => f x))
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
  rw [T, T, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  change _ = (∏ t, u (j t) * conj (u (i t))) * ∏ t, v (i t) * conj (v (j t))
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

private theorem column_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) = 1 := by
  classical
  have hu' : ∑ x, u x * conj (u x) = 1 := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have H (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) =
        ∏ t, u (i t) * conj (u (i t)) := by
    rw [Finset.sum_eq_single (i ∘ π)]
    · have hπ : i = (i ∘ π) ∘ π.symm := by ext t; simp
      unfold permMatrix
      rw [if_pos hπ, mul_one]
      simp only [Function.comp_apply, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp π (fun t => u (i t))]
    · intro j _ hj
      have h : i ≠ j ∘ π.symm := fun h => hj (by rw [h]; ext t; simp)
      simp [permMatrix, h]
    · simp
  simp_rw [H]
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => u x * conj (u x)), hu', Finset.prod_const_one]

private theorem weight_normalizer {d n : ℕ} (hd : 0 < d) :
    (symDimension d n : ℂ) * (1 / (∏ j : Fin n, (d + (j : ℕ) : ℂ))) * n.factorial = 1 := by
  have hprod : (∏ j : Fin n, (d + (j : ℕ) : ℂ)) = ↑(d.ascFactorial n) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    push_cast
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ => (d : ℂ) + (j : ℂ)) n
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul]
  simp only [symDimension, Nat.add_comm n d]
  have hchoose : 0 < (d + n - 1).choose n := Nat.choose_pos (by omega)
  have hcn : ((d + n - 1).choose n : ℂ) ≠ 0 := by exact_mod_cast hchoose.ne'
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp





private theorem moment_overlap {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u)
    (hint : ∀ i j : Fin n → a,
      Integrable (fun v => tensorPower n (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin n → a,
      (∫ v, tensorPower n (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix n π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) ∂μ) =
      (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial := by
  classical
  let c := 1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i, ∑ j, f i j * tensorPower n (MixedCloning.Optimal.pure v) i j := overlap_pow_expand n u v
  have hi (i j : Fin n → a) : Integrable
      (fun v => f i j * tensorPower n (MixedCloning.Optimal.pure v) i j) μ := (hint _ _).const_mul _
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix n π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, permMatrix n π i j) =
      c * ∑ π, f i j * permMatrix n π i j := by rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * permMatrix n π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * permMatrix n π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * permMatrix n π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin n)) : (∑ i, ∑ j, f i j * permMatrix n π i j) = 1 :=
        column_perm_sum n u hu π
      simp only [hsumπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, c]


private theorem unitary_measure_eq (d : ℕ) :
    MixedCloning.Optimal.unitaryMeasurable d = (Subtype.instMeasurableSpace :
      MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)) := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
  have hB : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.borelSpace _
  exact hB.measurable_eq.symm

private theorem cast_probability {G : Type} {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hp : @IsProbabilityMeasure G s μ) :
    @IsProbabilityMeasure G t (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hp

private theorem cast_invariant {G : Type} [Mul G] {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hi : @Measure.IsMulLeftInvariant G s _ μ) :
    @Measure.IsMulLeftInvariant G t _ (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hi

private theorem map_cast_measure {G H : Type} [MeasurableSpace H] {s t : MeasurableSpace G}
    (h : s = t) (μ : @Measure G s) (g : G → H) :
    @Measure.map G H t _ g (cast (congrArg (fun m => @Measure G m) h) μ) =
      @Measure.map G H s _ g μ := by
  subst t
  rfl

private def normalizedHaarBasis (d : ℕ) : IncoherentPurity.Adaptive.HaarBasis d where
  law := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
    (unitary_measure_eq d)) (haar d)
  probability := cast_probability (unitary_measure_eq d) (haar d) (haarProbability d)
  invariant U := by
    have h : Measure.IsMulLeftInvariant (haar d) := by unfold haar; infer_instance
    let μ' := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
      (unitary_measure_eq d)) (haar d)
    let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
    have : Measure.IsMulLeftInvariant μ' := cast_invariant (unitary_measure_eq d) (haar d) h
    exact map_mul_left_eq_self μ' U

private theorem transportHaarMoments
    (hHaar : ∀ {d : ℕ} (_hd : 0 < d) (H : IncoherentPurity.Adaptive.HaarBasis d) (r : ℕ),
      (∀ i j, Integrable (fun v => IncoherentPurity.Adaptive.tensorPower
        (IncoherentPurity.Adaptive.outer v) r i j) (IncoherentPurity.Adaptive.pureHaar H)) ∧
      (Matrix.of fun i j => ∫ v, IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) r i j
        ∂IncoherentPurity.Adaptive.pureHaar H) =
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),
          IncoherentPurity.Adaptive.permutationOp d r π)
    {a : Type} [Fintype a] (hd : 0 < Fintype.card a) (m : ℕ) (i j : Fin m → a) :
      Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) (unifPure a) ∧
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂unifPure a) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j := by
  classical
  let D := Fintype.card a
  let e := Fintype.equivFin a
  let vMap := fun v : Fin D → ℂ => fun x : a => v (e x)
  have hvMap : Measurable vMap := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let ν := IncoherentPurity.Adaptive.pureHaar (normalizedHaarBasis D)
  have hν : unifPure a = ν.map vMap := by
    unfold ν IncoherentPurity.Adaptive.pureHaar
    rw [dif_pos hd, unifPure, dif_pos hd]
    dsimp only [normalizedHaarBasis]
    rw [map_cast_measure (unitary_measure_eq D)]
    rw [Measure.map_map hvMap]
    · congr 1
      funext U x
      simp [vMap, e, Matrix.col]
    · exact (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _).measurable
  obtain ⟨hInt, hEq⟩ := hHaar hd (normalizedHaarBasis D) m
  have hf (v : Fin D → ℂ) : tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j =
      IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) m (e ∘ i) (e ∘ j) := rfl
  have hm : Measurable (fun v : a → ℂ => tensorPower m (MixedCloning.Optimal.pure v) i j) := by
    simp only [tensorPower, MixedCloning.Optimal.pure]
    fun_prop
  rw [hν]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hvMap.aemeasurable).mpr ?_, ?_⟩
  · change Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j) ν
    simp_rw [hf]
    exact hInt (e ∘ i) (e ∘ j)
  · rw [integral_map hvMap.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hf]
    have hentry := congrFun (congrFun hEq (e ∘ i)) (e ∘ j)
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_prod, Complex.ofReal_add,
      Complex.ofReal_natCast] at hentry
    rw [hentry]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hperm : (e ∘ i) = (e ∘ j) ∘ π.symm ↔ i = j ∘ π.symm := by
      constructor
      · intro h
        funext t
        exact e.injective (congrFun h t)
      · rintro rfl
        rfl
    simp [IncoherentPurity.Adaptive.permutationOp, permMatrix, hperm]






private theorem isSubGamma_map_iff {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {X : β → ℝ} (hX : Measurable X) (v c : ℝ) :
    IsSubGamma (μ.map f) X v c ↔ IsSubGamma μ (X ∘ f) v c := by
  have hmean : (∫ x, X x ∂μ.map f) = ∫ x, (X ∘ f) x ∂μ :=
    integral_map hf.aemeasurable hX.aestronglyMeasurable
  unfold IsSubGamma
  rw [Measure.isProbabilityMeasure_map_iff hf.aemeasurable,
    integrable_map_measure hX.aestronglyMeasurable hf.aemeasurable, hmean]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro _
  have hm : Measurable (fun x => Real.exp (t * (X x - ∫ x, (X ∘ f) x ∂μ))) :=
    (measurable_const.mul (hX.sub measurable_const)).exp
  rw [integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hm.aestronglyMeasurable]
  rfl




private theorem gamma_mean_self {a : ℝ} (ha : 0 < a) :
    Integrable (id : ℝ → ℝ) (gammaMeasure a a) ∧ ∫ x, x ∂gammaMeasure a a = 1 := by
  let ν := gammaMeasure (a+1) a
  let μ := gammaMeasure a a
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure (by linarith) ha
  have hn (x : ℝ) : gammaPDF a a x * ENNReal.ofReal x = gammaPDF (a+1) a x := by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.Gamma_add_one ha.ne', show a + 1 - 1 = a by ring,
        Real.rpow_add_one ha.ne']
      by_cases hx' : x = 0
      · subst x
        simp [Real.zero_rpow ha.ne']
      · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx')
        have hxpow : x ^ a = x ^ (a - 1) * x := by
          conv_lhs => rw [show a = a - 1 + 1 by ring, Real.rpow_add_one hxp.ne']
        rw [hxpow]
        field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne']
    · rw [gammaPDF_of_neg (lt_of_not_ge hx), gammaPDF_of_neg (lt_of_not_ge hx), zero_mul]
  have hmeas : Measurable (gammaPDF a a) := by
    exact (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hpos : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [ae_iff]
    change (gammaMeasure a a) {x | ¬0 ≤ x} = 0
    simp only [not_le]
    change (gammaMeasure a a) (Iio 0) = 0
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
    rw [setLIntegral_congr_fun measurableSet_Iio (fun x hx => gammaPDF_of_neg hx), lintegral_zero]
  have hL : (∫⁻ x, ENNReal.ofReal x ∂μ) = 1 := by
    unfold μ gammaMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal x)]
    simp_rw [Pi.mul_apply, hn]
    exact lintegral_gammaPDF_eq_one (by linarith) ha
  constructor
  · refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖x‖ₑ ∂μ) < ∞
    refine (show (∫⁻ x, ‖x‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal x ∂μ from ?_).trans_lt
      (hL.trans_lt ENNReal.one_lt_top)
    apply lintegral_congr_ae
    filter_upwards [hpos] with x hx
    rw [← ofReal_norm, Real.norm_of_nonneg hx]
  · rw [integral_eq_lintegral_of_nonneg_ae hpos measurable_id.aestronglyMeasurable, hL]
    simp





open scoped ProbabilityTheory

private theorem compare_centered_exponential_gamma {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (a t : ℝ) (ha : 0 < a)
    (hZ : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (t * (p.1.1 * p.1.2 - p.2.1 * p.2.2)))
      (((gammaMeasure a a).prod μ).prod ((gammaMeasure a a).prod μ))) :
    Integrable (fun x => Real.exp (t * (x - ∫ y, y ∂μ))) μ ∧
      (∫ x, Real.exp (t * (x - ∫ y, y ∂μ)) ∂μ) ≤
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), Real.exp (t * (p.1.1 * p.1.2 - p.2.1 * p.2.2))
        ∂(((gammaMeasure a a).prod μ).prod ((gammaMeasure a a).prod μ)) := by
  let γ := gammaMeasure a a
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ha ha
  let ν := γ.prod μ
  let H (p : (ℝ × ℝ) × (ℝ × ℝ)) := Real.exp (t * (p.1.1 * p.1.2 - p.2.1 * p.2.2))
  let M := ∫ y, y ∂μ
  let F (x : ℝ) := Real.exp (t * (x - M))
  let K (p : ℝ × ℝ) := ∫ q, H (p,q) ∂ν
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ha ha
  obtain ⟨hγ, hγmean⟩ := gamma_mean_self ha
  have hνQ : Integrable (fun q : ℝ × ℝ => q.1 * q.2) ν := hγ.mul_prod hμ
  have hνmean : (∫ q : ℝ × ℝ, q.1 * q.2 ∂ν) = M := by
    have h := integral_prod_mul (μ := γ) (ν := μ) (id : ℝ → ℝ) (id : ℝ → ℝ)
    change _ = (∫ x, x ∂γ) * M at h
    rw [show (∫ x, x ∂γ) = 1 from hγmean, one_mul] at h
    exact h
  have hK : Integrable K ν := hZ.integral_prod_left
  let B (p : ℝ × ℝ) := Real.exp (t * (p.1 * p.2 - M))
  have hBmeas : Measurable B := by unfold B; fun_prop
  have hBbound : B ≤ᵐ[ν] K := by
    filter_upwards [hZ.prod_right_ae] with p hp
    have hp_int : Integrable (fun q : ℝ × ℝ => t * (p.1 * p.2 - q.1 * q.2)) ν :=
      ((integrable_const _).sub hνQ).const_mul _
    have h := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) hp_int hp
    rw [integral_const_mul, integral_sub (integrable_const _) hνQ, integral_const, probReal_univ,
      one_smul, hνmean] at h
    exact h
  have hB : Integrable B ν := Integrable.mono' hK hBmeas.aestronglyMeasurable <|
    hBbound.mono fun p hp => (show ‖B p‖ = B p by simp [B]).trans_le hp
  let J (x : ℝ) := ∫ g, B (g,x) ∂γ
  have hJ : Integrable J μ := hB.integral_prod_right
  have hJF : F ≤ᵐ[μ] J := by
    filter_upwards [hB.prod_left_ae] with x hx
    have hxint : Integrable (fun g : ℝ => t * (g * x - M)) γ := ((hγ.mul_const _).sub (integrable_const _)).const_mul _
    have h := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) hxint hx
    have hgm : Integrable (fun g : ℝ => g * x) γ := hγ.mul_const x
    rw [integral_const_mul, integral_sub hgm (integrable_const _), integral_mul_const,
      show (∫ g : ℝ, g ∂γ) = 1 from hγmean, integral_const, probReal_univ, one_smul, one_mul] at h
    exact h
  have hFmeas : Measurable F := by unfold F; fun_prop
  have hF : Integrable F μ := Integrable.mono' hJ hFmeas.aestronglyMeasurable <|
    hJF.mono fun x hx => (show ‖F x‖ = F x by simp [F]).trans_le hx
  refine ⟨hF, ?_⟩
  change (∫ x, F x ∂μ) ≤ ∫ p, H p ∂ν.prod ν
  calc
    _ ≤ ∫ x, J x ∂μ := integral_mono_ae hF hJ hJF
    _ = ∫ p, B p ∂ν := (integral_prod_symm B hB).symm
    _ ≤ ∫ p, K p ∂ν := integral_mono_ae hB hK hBbound
    _ = _ := (integral_prod H hZ).symm





private theorem subGamma_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v c : ℝ} (h : IsSubGamma μ X v c) (a : ℝ) :
    IsSubGamma μ (fun x => X x - a) v c := by
  have := h.1
  have hint : Integrable (fun x => X x - a) μ := h.2.1.sub (integrable_const a)
  have hmean : (∫ x, (X x - a) ∂μ) = (∫ x, X x ∂μ) - a := by
    rw [integral_sub h.2.1 (integrable_const a), integral_const, probReal_univ, one_smul]
  refine ⟨h.1, hint, fun t ht => ?_⟩
  rw [hmean]
  have he (x : Ω) : X x - a - ((∫ x, X x ∂μ) - a) = X x - ∫ x, X x ∂μ := by ring
  simp_rw [he]
  exact h.2.2 t ht

private theorem subGamma_diff_same_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {vX vY c : ℝ} (hX : IsSubGamma μ X vX c) (hY : IsSubGamma μ Y vY c) :
    IsSubGamma μ (fun x => X x - Y x) (2 * (vX + vY)) (2*c) := by
  have := hX.1
  refine ⟨hX.1, hX.2.1.sub hY.2.1, fun t ht => ?_⟩
  have ht' : c * |2*t| < 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith only [ht]
  have ht'' : c * |-(2*t)| < 1 := by rwa [abs_neg]
  let mX := ∫ x, X x ∂μ
  let mY := ∫ x, Y x ∂μ
  let A (x : Ω) := Real.exp (t * (X x - mX))
  let B (x : Ω) := Real.exp (-t * (Y x - mY))
  have hA := hX.2.2 (2*t) ht'
  have hB := hY.2.2 (-(2*t)) ht''
  have hAsq : (fun x => A x ^ 2) = fun x => Real.exp ((2*t) * (X x - mX)) := by
    funext x
    dsimp only [A]
    rw [pow_two, ← Real.exp_add]
    ring_nf
  have hBsq : (fun x => B x ^ 2) = fun x => Real.exp (-(2*t) * (Y x - mY)) := by
    funext x
    dsimp only [B]
    rw [pow_two, ← Real.exp_add]
    ring_nf
  have hAint : Integrable (fun x => A x ^ 2) μ := hAsq.symm ▸ hA.1
  have hBint : Integrable (fun x => B x ^ 2) μ := hBsq.symm ▸ hB.1
  have hmA : MemLp A 2 μ := (memLp_two_iff_integrable_sq ((aemeasurable_const.mul (hX.2.1.aemeasurable.sub aemeasurable_const)).exp.aestronglyMeasurable)).mpr hAint
  have hmB : MemLp B 2 μ := (memLp_two_iff_integrable_sq ((aemeasurable_const.mul (hY.2.1.aemeasurable.sub aemeasurable_const)).exp.aestronglyMeasurable)).mpr hBint
  have hAB : Integrable (fun x => A x * B x) μ := hmA.integrable_mul hmB
  have hEq (x : Ω) : Real.exp (t * (X x - Y x - (mX - mY))) = A x * B x := by
    dsimp only [A, B]
    rw [← Real.exp_add]
    ring_nf
  rw [integral_sub hX.2.1 hY.2.1]
  change Integrable (fun x => Real.exp (t * (X x - Y x - (mX - mY)))) μ ∧
    (∫ x, Real.exp (t * (X x - Y x - (mX - mY))) ∂μ) ≤ _
  simp_rw [hEq]
  refine ⟨hAB, ?_⟩
  have hAsup : (∫ x, A x ^ 2 ∂μ) ≤ Real.exp (vX * (2*t)^2 / (2*(1-c*|2*t|))) := by rw [hAsq]; exact hA.2
  have hBsup : (∫ x, B x ^ 2 ∂μ) ≤ Real.exp (vY * (2*t)^2 / (2*(1-c*|2*t|))) := by
    rw [hBsq]; simpa only [neg_sq, abs_neg] using hB.2
  calc
    _ ≤ Real.sqrt (∫ x, A x ^ 2 ∂μ) * Real.sqrt (∫ x, B x ^ 2 ∂μ) := by
      have Ha : ‖hmA.toLp A‖ ^ 2 = ∫ x, A x ^ 2 ∂μ := by
        rw [@norm_sq_eq_re_inner ℝ, MeasureTheory.L2.inner_def]
        simp only [RCLike.re_to_real]
        apply integral_congr_ae
        filter_upwards [hmA.coeFn_toLp] with x hx
        simp [hx, pow_two]
      have Hb : ‖hmB.toLp B‖ ^ 2 = ∫ x, B x ^ 2 ∂μ := by
        rw [@norm_sq_eq_re_inner ℝ, MeasureTheory.L2.inner_def]
        simp only [RCLike.re_to_real]
        apply integral_congr_ae
        filter_upwards [hmB.coeFn_toLp] with x hx
        simp [hx, pow_two]
      have H : inner ℝ (hmA.toLp A) (hmB.toLp B) = ∫ x, A x * B x ∂μ := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hmA.coeFn_toLp, hmB.coeFn_toLp] with x hx hy
        simp [hx, hy, mul_comm]
      rw [← H, ← Ha, ← Hb, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      exact real_inner_le_norm _ _
    _ ≤ _ := by
      refine (mul_le_mul (Real.sqrt_le_sqrt hAsup) (Real.sqrt_le_sqrt hBsup) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      have hExp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
        conv_lhs => rw [show x = (2 : ℕ) * (x/2) by push_cast; ring, Real.exp_nat_mul, Real.sqrt_sq (Real.exp_nonneg _)]
      rw [hExp, hExp, ← Real.exp_add]
      congr 1
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      field_simp



private theorem hayashi_probability {D n : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (hu : IsUnitVec u) :
    IsProbabilityMeasure (hayashiLaw n u) := by
  let μ := unifPure (Fin D)
  let a := Fin D
  have hd : 0 < Fintype.card a := by simpa [a] using hD
  let W := fun v : a → ℂ => hayashiWeight n u v
  have hW : Continuous W := continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id
  have hnon (v : a → ℂ) : 0 ≤ W v := by unfold W hayashiWeight; positivity
  have hInt : Integrable W μ := by
    rw [show μ = (haar (Fintype.card a)).map (firstColumn hd) from unifPure_eq_map_firstColumn hd]
    apply (integrable_map_measure hW.aestronglyMeasurable (continuous_firstColumn hd).measurable.aemeasurable).mpr
    exact (hW.comp (continuous_firstColumn hd)).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have hMoment := transportHaarMoments @HKOT23.BHH.local_haar_moments hd n
  have h := moment_overlap n u hu (fun i j => (hMoment i j).1) (fun i j => (hMoment i j).2)
  have hmean : (∫ v, (W v : ℂ) ∂μ) = 1 := by
    simp only [W, hayashiWeight, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [integral_const_mul, h, ← mul_assoc]
    exact weight_normalizer hd
  have hmeanReal : (∫ v, W v ∂μ) = 1 := by
    rw [integral_complex_ofReal] at hmean
    exact_mod_cast hmean
  constructor
  unfold hayashiLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ v, ENNReal.ofReal (W v) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hnon), hmeanReal, ENNReal.ofReal_one]

private theorem y_integrable {D n : ℕ} (hD : 0 < D) (u : Fin D → ℂ) (O : Matrix (Fin D) (Fin D) ℂ) :
    Integrable (id : ℝ → ℝ) (yLaw D n O u) := by
  let a := Fin D
  let Y := fun v : a → ℂ => ((n + D : ℝ) / n) * rtr (O * MixedCloning.Optimal.pure v)
  have hY : Continuous Y := by
    apply continuous_const.mul
    apply Complex.continuous_re.comp
    apply Continuous.matrix_trace
    apply continuous_const.matrix_mul
    apply continuous_matrix
    intro i j
    simp only [MixedCloning.Optimal.pure]
    fun_prop
  change Integrable id ((hayashiLaw n u).map Y)
  apply (integrable_map_measure measurable_id.aestronglyMeasurable hY.measurable.aemeasurable).mpr
  change Integrable Y (hayashiLaw n u)
  let W := fun v : a → ℂ => hayashiWeight n u v
  have hW : Continuous W := continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id
  have hnon (v : a → ℂ) : 0 ≤ W v := by unfold W hayashiWeight; positivity
  unfold hayashiLaw
  rw [integrable_withDensity_iff_integrable_smul₀' hW.measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hnon _), smul_eq_mul]
  have hd : 0 < Fintype.card a := by simpa [a] using hD
  rw [unifPure_eq_map_firstColumn hd]
  have h := hW.mul hY
  exact (integrable_map_measure h.aestronglyMeasurable (continuous_firstColumn hd).measurable.aemeasurable).mpr <|
    (h.comp (continuous_firstColumn hd)).integrable_of_hasCompactSupport isClosed_closure.isCompact

private theorem pure_subgamma_posSemidef {D n : ℕ} (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ)
    (hu : IsUnitVec u) (O : Matrix (Fin D) (Fin D) ℂ) (hO : O.PosSemidef) (hOn : opNorm O ≤ 1) :
    IsSubGamma (hayashiLaw n u) (fun v => rtr (O * gpsEst n v))
      ((2 * rtr (O * O) + 4 * n * rtr (O * O * MixedCloning.Optimal.pure u)) / (n : ℝ)^2)
      (1 / (n : ℝ)) := by
  have hprob := hayashi_probability (n := n) hD u hu
  let μ := yLaw D n O u
  let Y := fun v : Fin D → ℂ => ((n + D : ℝ) / n) * rtr (O * MixedCloning.Optimal.pure v)
  have hY : Measurable Y := by
    apply Measurable.mul measurable_const
    apply Complex.continuous_re.measurable.comp
    apply Continuous.measurable
    apply Continuous.matrix_trace
    apply continuous_const.matrix_mul
    apply continuous_matrix
    intro i j
    simp only [MixedCloning.Optimal.pure]
    fun_prop
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hY.aemeasurable
  let a : ℝ := n + D
  have ha : 0 < a := by dsimp [a]; positivity
  let γ := gammaMeasure a a
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ha ha
  let ν := γ.prod μ
  let f : ℝ × ℝ → ℝ := fun q => q.1 * q.2
  have hf : Measurable f := by unfold f; fun_prop
  have hmap : (zLaw D n O u).prod (zLaw D n O u) = (ν.prod ν).map (Prod.map f f) := by
    change (ν.map f).prod (ν.map f) = _
    exact Measure.map_prod_map _ _ hf hf
  have hSub : IsSubGamma μ id
      ((2 * rtr (O * O) + 4 * n * rtr (O * O * MixedCloning.Optimal.pure u)) / (n : ℝ)^2) (1 / (n : ℝ)) := by
    refine ⟨hμ, y_integrable hD u O, fun t ht => ?_⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ht' : |t| < n := by
      rw [one_div, inv_mul_eq_div, div_lt_iff₀ hn', one_mul] at ht
      exact ht
    obtain ⟨hE, hmgf⟩ := lemma_4_6 D n hD hn u hu O hO hOn t ht'
    rw [hmap] at hE hmgf
    have hmeas : Measurable (fun p : ℝ × ℝ => Real.exp (t * (p.1 - p.2))) := by fun_prop
    have hc := compare_centered_exponential_gamma (y_integrable hD u O) a t ha
      ((integrable_map_measure hmeas.aestronglyMeasurable (hf.prodMap hf).aemeasurable).mp hE)
    refine ⟨hc.1, hc.2.trans ?_⟩
    rw [integral_map (hf.prodMap hf).aemeasurable hmeas.aestronglyMeasurable] at hmgf
    refine hmgf.trans_eq ?_
    congr 1
    rw [one_div, inv_mul_eq_div]
    have hd : 1 - |t| / (n : ℝ) ≠ 0 := by
      have := (div_lt_one hn').2 ht'
      linarith
    field_simp
    <;> ring
  have hPure := (isSubGamma_map_iff (hayashiLaw n u) hY measurable_id _ _).mp hSub
  have hshift := subGamma_shift hPure ((rtr O) / (n : ℝ))
  have htrace (v : Fin D → ℂ) : rtr (O * gpsEst n v) = Y v - rtr O / (n : ℝ) := by
    unfold gpsEst rtr Y
    simp only [mul_sub, mul_smul_comm, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Fintype.card_fin]
    rw [← Complex.ofReal_natCast D, ← Complex.ofReal_natCast n, ← Complex.ofReal_add,
      ← Complex.ofReal_div, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change _ = (↑n + ↑D) / (↑n : ℝ) * (O * MixedCloning.Optimal.pure v).trace.re - O.trace.re / ↑n
    ring
  simp_rw [htrace]
  exact hshift

end SpecBeyondKW.Proposition41

open SpecBeyondKW.Proposition41

open SpecBeyondKW

set_option maxHeartbeats 400000 in
private theorem SpecBeyondKW.proposition_4_1 (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ) (hu : IsUnitVec u)
    (O : Matrix (Fin D) (Fin D) ℂ) (hOn : opNorm O ≤ 1) :
    let vpar : ℝ := (2 * rtr (O * O) + 4 * n * rtr (O * O * MixedCloning.Optimal.pure u)) / (n : ℝ)^2
    let c : ℝ := 1 / (n : ℝ)
    (O.PosSemidef → IsSubGamma (hayashiLaw n u) (fun v => rtr (O * gpsEst n v)) vpar c) ∧
      (O.IsHermitian → IsSubGamma (hayashiLaw n u) (fun v => rtr (O * gpsEst n v)) (2 * vpar) (2 * c)) := by
  constructor
  · exact fun hO => pure_subgamma_posSemidef hD hn u hu O hO hOn
  · intro hO
    let P := O⁺
    let N := O⁻
    have hPN : P - N = O := CFC.posPart_sub_negPart O (Matrix.isHermitian_iff_isSelfAdjoint.mp hO)
    have hP : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)
    have hN : N.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg _)
    have hPn : opNorm P ≤ 1 := (CStarAlgebra.norm_posPart_le O).trans hOn
    have hNn : opNorm N ≤ 1 := (CStarAlgebra.norm_negPart_le O).trans hOn
    have hPC := pure_subgamma_posSemidef hD hn u hu P hP hPn
    have hNC := pure_subgamma_posSemidef hD hn u hu N hN hNn
    have hs := subGamma_diff_same_scale hPC hNC
    have hV (A B : Matrix (Fin D) (Fin D) ℂ) : rtr (A + B) = rtr A + rtr B := by
      unfold rtr
      rw [Matrix.trace_add, Complex.add_re]
    have hSq : O*O = P*P + N*N := by
      rw [← hPN, sub_mul, mul_sub, mul_sub, show P * N = 0 from CFC.posPart_mul_negPart O,
        show N * P = 0 from CFC.negPart_mul_posPart O, sub_zero, zero_sub, sub_neg_eq_add]
    have hf (v : Fin D → ℂ) : rtr (P * gpsEst n v) - rtr (N * gpsEst n v) = rtr (O * gpsEst n v) := by
      rw [← hPN, sub_mul]
      unfold rtr
      rw [Matrix.trace_sub, Complex.sub_re]
    have hv : (2 * rtr (P*P) + 4 * n * rtr (P*P * MixedCloning.Optimal.pure u)) / (n : ℝ)^2 +
        (2 * rtr (N*N) + 4 * n * rtr (N*N * MixedCloning.Optimal.pure u)) / (n : ℝ)^2 =
        (2 * rtr (O*O) + 4 * n * rtr (O*O * MixedCloning.Optimal.pure u)) / (n : ℝ)^2 := by
      rw [hSq, add_mul, hV, hV]
      ring
    simp_rw [hf, hv] at hs
    exact hs

end

noncomputable section
open Matrix MeasureTheory MixedCloning.Optimal InnerProductSpace Equiv ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexConjugate ComplexOrder ENNReal ProbabilityTheory
namespace SpecBeyondKW.Proposition47


private theorem trace_kron_ptrace {d r : ℕ} (O : Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
    rtr ((O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * A) = rtr (O * ptrace2 A) := by
  unfold rtr
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, ptrace2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hy
    simp [Matrix.one_apply_ne (Ne.symm hy)]
  · simp

private theorem rtr_kron_square {d r : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) :
    let K := O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    rtr (K * K) = (r : ℝ) * rtr (O * O) := by
  dsimp only
  rw [← mul_kronecker_mul, Matrix.one_mul, rtr, trace_kronecker, trace_one, Fintype.card_fin,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, mul_comm]
  rfl

private theorem trace_submatrix_equiv {a b : Type} [Fintype a] [Fintype b]
    (e : b ≃ a) (M : Matrix a a ℂ) : (M.submatrix e e).trace = M.trace := by
  unfold Matrix.trace Matrix.diag
  exact Equiv.sum_comp e (fun i => M i i)

private theorem reindex_gpsEst {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : b ≃ a) (n : ℕ) (v : a → ℂ) :
    (gpsEst n v).submatrix e e = gpsEst n (v ∘ e) := by
  ext i j
  simp only [gpsEst, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.card_congr e, Function.comp_apply, MixedCloning.Optimal.pure]
  simp only [Matrix.one_apply, e.injective.eq_iff]

private theorem opNorm_le_of_quad {a : Type} [Fintype a] [DecidableEq a] (A : Matrix a a ℂ)
    (hA : A.IsHermitian) (h : ∀ x : a → ℂ, |expect A x| ≤ ∑ i, ‖x i‖ ^ 2) :
    opNorm A ≤ 1 := by
  let L := (Matrix.toEuclideanCLM (n := a) (𝕜 := ℂ)) A
  have hL : L.toLinearMap.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  change ‖L‖ ≤ 1
  rw [L.norm_eq_iSup_rayleighQuotient hL]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have he : L.reApplyInnerSelf x = expect A (WithLp.ofLp x) := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re,
      EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, dotProduct_comm]
    rfl
  have hb := h (WithLp.ofLp x)
  rw [← x.norm_sq_eq, ← he] at hb
  simp only [ContinuousLinearMap.rayleighQuotient, abs_div, abs_pow, abs_norm]
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr (by simpa using hb)

private theorem quad_le_of_opNorm {a : Type} [Fintype a] [DecidableEq a] (A : Matrix a a ℂ)
    (hA : opNorm A ≤ 1) (x : a → ℂ) : |expect A x| ≤ ∑ i, ‖x i‖ ^ 2 := by
  let L := (Matrix.toEuclideanCLM (n := a) (𝕜 := ℂ)) A
  let X : EuclideanSpace ℂ a := WithLp.toLp 2 x
  have he : L.reApplyInnerSelf X = expect A x := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re,
      EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, dotProduct_comm]
    rfl
  have hn : ‖L‖ ≤ 1 := hA
  rw [← he, ← show ‖X‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 from X.norm_sq_eq]
  calc
    _ ≤ ‖inner ℂ (L X) X‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖L X‖ * ‖X‖ := norm_inner_le_norm _ _
    _ ≤ (‖L‖ * ‖X‖) * ‖X‖ := mul_le_mul_of_nonneg_right (L.le_opNorm X) (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc, ← sq]; exact mul_le_of_le_one_left (sq_nonneg _) hn

private theorem expect_kron_one {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d × Fin r → ℂ) :
    expect (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) w = ∑ z : Fin r, expect A (fun i => w (i,z)) := by
  unfold expect
  rw [← Complex.re_sum]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kronecker_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hy
    simp [Matrix.one_apply_ne (Ne.symm hy)]
  · simp

private theorem opNorm_kron_one_le {d r : ℕ} (O : Matrix (Fin d) (Fin d) ℂ)
    (hOh : O.IsHermitian) (hOn : opNorm O ≤ 1) :
    opNorm (O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) ≤ 1 := by
  apply opNorm_le_of_quad
  · rw [Matrix.IsHermitian, conjTranspose_kronecker, hOh.eq, conjTranspose_one]
  · intro x
    rw [expect_kron_one, Fintype.sum_prod_type, Finset.sum_comm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun z _ =>
      quad_le_of_opNorm O hOn (fun i => x (i,z))

private theorem opNorm_submatrix_le {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : b ≃ a) (A : Matrix a a ℂ) (hA : A.IsHermitian) (hAn : opNorm A ≤ 1) :
    opNorm (A.submatrix e e) ≤ 1 := by
  apply opNorm_le_of_quad _ (hA.submatrix e)
  intro x
  let y := x ∘ e.symm
  have he : expect (A.submatrix e e) x = expect A y := by
    unfold expect
    have hv := Matrix.submatrix_mulVec_equiv A x e e
    rw [hv]
    congr 1
    simp only [dotProduct, Function.comp_apply, Pi.star_apply]
    simpa [y] using Equiv.sum_comp e (fun i => star (y i) * (A *ᵥ y) i)
  rw [he]
  exact (quad_le_of_opNorm A hAn y).trans_eq (Equiv.sum_comp e (fun j => ‖y j‖ ^ 2) |>.symm.trans
    (Finset.sum_congr rfl fun j _ => by simp [y]))





private theorem submatrix_posSemidef {a b : Type} [Fintype a] [Fintype b]
    (e : b ≃ a) (A : Matrix a a ℂ) (hA : A.PosSemidef) : (A.submatrix e e).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hA.isHermitian.submatrix e, ?_⟩
  intro x
  let y := x ∘ e.symm
  rw [Matrix.submatrix_mulVec_equiv]
  have he : star x ⬝ᵥ ((A *ᵥ y) ∘ e) = star y ⬝ᵥ (A *ᵥ y) := by
    simp only [dotProduct, Function.comp_apply, Pi.star_apply]
    simpa [y] using Equiv.sum_comp e (fun i => star (y i) * (A *ᵥ y) i)
  rw [he]
  exact hA.dotProduct_mulVec_nonneg y

private theorem ptrace2_gps_reindex {d r : ℕ} (D n : ℕ) (e : Fin D ≃ Fin d × Fin r)
    (O : Matrix (Fin d) (Fin d) ℂ) (v : Fin d × Fin r → ℂ) :
    let K := O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    let A := K.submatrix e e
    rtr (A * gpsEst n (v ∘ e)) = rtr (O * mixEst n v) := by
  dsimp only
  rw [← reindex_gpsEst e, Matrix.submatrix_mul_equiv]
  unfold rtr
  rw [trace_submatrix_equiv e]
  exact trace_kron_ptrace _ _

private theorem rtr_square_purif_reindex {d r D : ℕ} (e : Fin D ≃ Fin d × Fin r)
    (O : Matrix (Fin d) (Fin d) ℂ) (u : Fin d × Fin r → ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsPurification ρ u) :
    let K := O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    let A := K.submatrix e e
    rtr (A * A * MixedCloning.Optimal.pure (u ∘ e)) = rtr (O * O * ρ) := by
  dsimp only
  have hP : MixedCloning.Optimal.pure (u ∘ e) = (MixedCloning.Optimal.pure u).submatrix e e := rfl
  rw [hP, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  unfold rtr
  rw [trace_submatrix_equiv e, ← mul_kronecker_mul, Matrix.one_mul]
  change rtr ((((O * O) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) * MixedCloning.Optimal.pure u) = _
  rw [trace_kron_ptrace, hρ]
  rfl





private theorem submatrix_commutes_rtr_square {a b : Type} [Fintype a] [Fintype b]
    (e : b ≃ a) (A : Matrix a a ℂ) : rtr (A.submatrix e e * A.submatrix e e) = rtr (A * A) := by
  unfold rtr
  rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv e]

private theorem continuous_relabel {a : Type} [Fintype a] :
    Continuous (fun v : a → ℂ => v ∘ (Fintype.equivFin a).symm) :=
  continuous_pi fun _ => continuous_apply _

private theorem dotProduct_relabel {a : Type} [Fintype a] (u v : a → ℂ) :
    star (v ∘ (Fintype.equivFin a).symm) ⬝ᵥ (u ∘ (Fintype.equivFin a).symm) = star v ⬝ᵥ u := by
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact Equiv.sum_comp (Fintype.equivFin a).symm (fun i => star (v i) * u i)

private theorem haar_relabel_column {D : ℕ} (h : 0 < D) (σ : Equiv.Perm (Fin D)) :
    (haar D).map (fun (U : Matrix.unitaryGroup (Fin D) ℂ) x => (U : Matrix (Fin D) (Fin D) ℂ) (σ x) ⟨0,h⟩) =
      (haar D).map (fun (U : Matrix.unitaryGroup (Fin D) ℂ) x => (U : Matrix (Fin D) (Fin D) ℂ) x ⟨0,h⟩) := by
  let P : Matrix.unitaryGroup (Fin D) ℂ := ⟨σ.permMatrix ℂ, by
    constructor
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
        mul_inv_cancel, Matrix.permMatrix_one]
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
        inv_mul_cancel, Matrix.permMatrix_one]⟩
  let F (U : Matrix.unitaryGroup (Fin D) ℂ) : Fin D → ℂ :=
    fun x => (U : Matrix (Fin D) (Fin D) ℂ) x ⟨0,h⟩
  have hF : Measurable F := (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _).measurable
  have : Measure.IsMulLeftInvariant (haar D) := by unfold haar; infer_instance
  conv_rhs => rw [← map_mul_left_eq_self (haar D) P, Measure.map_map hF (measurable_const_mul P)]
  congr 1
  funext U i
  change (U : Matrix (Fin D) (Fin D) ℂ) (σ i) ⟨0,h⟩ =
    (σ.permMatrix ℂ * (U : Matrix (Fin D) (Fin D) ℂ)) i ⟨0,h⟩
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private theorem unifPure_fin_column {D : ℕ} (h : 0 < D) :
    unifPure (Fin D) = (haar D).map (fun (U : Matrix.unitaryGroup (Fin D) ℂ) x => (U : Matrix (Fin D) (Fin D) ℂ) x ⟨0,h⟩) := by
  have eh : Fintype.card (Fin D) = D := Fintype.card_fin D
  let K (k : ℕ) (e : Fin D ≃ Fin k) (hk : 0 < k) :=
    (haar k).map fun (U : Matrix.unitaryGroup (Fin k) ℂ) x => (U : Matrix (Fin k) (Fin k) ℂ) (e x) ⟨0,hk⟩
  have hs (k : ℕ) (hkD : k = D) (e : Fin D ≃ Fin k) (hk : 0 < k) :
      K k e hk = (haar D).map (fun (U : Matrix.unitaryGroup (Fin D) ℂ) x => (U : Matrix (Fin D) (Fin D) ℂ) x ⟨0,h⟩) := by
    subst k
    exact haar_relabel_column h e
  rw [unifPure, dif_pos (eh.symm ▸ h)]
  refine Eq.trans ?_ (hs _ eh (Fintype.equivFin (Fin D)) (eh.symm ▸ h))
  congr 1
  funext U x
  simp [Matrix.col]

private theorem unifPure_map_relabel {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    (unifPure a).map (fun v => v ∘ (Fintype.equivFin a).symm) = unifPure (Fin (Fintype.card a)) := by
  classical
  let D := Fintype.card a
  let f := fun v : a → ℂ => v ∘ (Fintype.equivFin a).symm
  let G (U : Matrix.unitaryGroup (Fin D) ℂ) : a → ℂ :=
    fun x => (U : Matrix (Fin D) (Fin D) ℂ) (Fintype.equivFin a x) ⟨0,h⟩
  have hG : Continuous G := continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _
  have h0 : unifPure a = (haar D).map G := by
    rw [unifPure, dif_pos h]
    congr 1
    funext U x
    simp [G, Matrix.col]
  change (unifPure a).map f = _
  rw [h0, Measure.map_map continuous_relabel.measurable hG.measurable, unifPure_fin_column h]
  congr 1
  funext U x
  simp [Function.comp_def, G]





private theorem map_withDensity_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hf hs), ← lintegral_indicator hs,
    lintegral_map (hg.indicator hs) hf]
  congr 1

private theorem hayashiLaw_map_relabel {a : Type} [Fintype a] (h : 0 < Fintype.card a)
    (n : ℕ) (u : a → ℂ) :
    (hayashiLaw n u).map (fun v => v ∘ (Fintype.equivFin a).symm) =
      hayashiLaw n (u ∘ (Fintype.equivFin a).symm) := by
  let f := fun v : a → ℂ => v ∘ (Fintype.equivFin a).symm
  let g := fun v : Fin (Fintype.card a) → ℂ =>
    ENNReal.ofReal (hayashiWeight n (f u) v)
  have hfg : (fun v => ENNReal.ofReal (hayashiWeight n u v)) = g ∘ f := by
    funext v
    simp only [g, Function.comp_apply, hayashiWeight, f, Fintype.card_fin, dotProduct_relabel]
  unfold hayashiLaw
  rw [hfg, map_withDensity_comp (unifPure a) continuous_relabel.measurable,
    unifPure_map_relabel h]
  apply Measurable.ennreal_ofReal
  unfold hayashiWeight
  exact measurable_const.mul (((continuous_id.star.dotProduct continuous_const).norm.pow _).measurable)





private theorem overlap_pow_expand {a : Type} [Fintype a] (n : ℕ) (u v : a → ℂ) :
    (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i : Fin n → a, ∑ j : Fin n → a,
        (∏ t, u (j t) * conj (u (i t))) * tensorPower n (MixedCloning.Optimal.pure v) i j := by
  have hnorm : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ((star v ⬝ᵥ u) * conj (star v ⬝ᵥ u)) ^ n := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
  rw [hnorm, mul_pow]
  have T (f : a → ℂ) : (∑ x, f x) ^ n = ∑ i : Fin n → a, ∏ t, f (i t) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin n) x => f x))
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
  rw [T, T, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  change _ = (∏ t, u (j t) * conj (u (i t))) * ∏ t, v (i t) * conj (v (j t))
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

private theorem column_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) = 1 := by
  classical
  have hu' : ∑ x, u x * conj (u x) = 1 := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have H (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) =
        ∏ t, u (i t) * conj (u (i t)) := by
    rw [Finset.sum_eq_single (i ∘ π)]
    · have hπ : i = (i ∘ π) ∘ π.symm := by ext t; simp
      unfold permMatrix
      rw [if_pos hπ, mul_one]
      simp only [Function.comp_apply, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp π (fun t => u (i t))]
    · intro j _ hj
      have h : i ≠ j ∘ π.symm := fun h => hj (by rw [h]; ext t; simp)
      simp [permMatrix, h]
    · simp
  simp_rw [H]
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => u x * conj (u x)), hu', Finset.prod_const_one]

private theorem slot_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (x y : a) (π : Equiv.Perm (Fin (n+1))) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)) =
    if π 0 = 0 then (if x = y then 1 else 0) else u x * conj (u y) := by
  classical
  let normalize (v : a) : ℂ := u v * conj (u v)
  have hnorm : ∑ v, normalize v = 1 := by
    simp_rw [normalize, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have hm (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) *
        permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)) =
      if y = Fin.cons (α := fun _ => a) x i (π 0) then
        ∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) * conj (u (i t)) else 0 := by
    let j₀ (t : Fin n) := Fin.cons (α := fun _ => a) x i (π t.succ)
    have huv (j : Fin n → a) : Fin.cons (α := fun _ => a) x i = Fin.cons (α := fun _ => a) y j ∘ π.symm ↔
        y = Fin.cons (α := fun _ => a) x i (π 0) ∧ j = j₀ := by
      constructor
      · intro h
        constructor
        · have hh := congrFun h (π 0)
          simpa using hh.symm
        · ext t
          have hh := congrFun h (π t.succ)
          simpa [j₀] using hh.symm
      · intro ⟨hy, hj⟩
        ext t
        have ht : t = π (π.symm t) := (π.apply_symm_apply t).symm
        conv_lhs => rw [ht]
        simp only [Function.comp_apply]
        refine Fin.cases ?_ (fun k => ?_) (π.symm t)
        · simpa using hy.symm
        · rw [Fin.cons_succ, hj]
    rw [Finset.sum_eq_single j₀]
    · unfold permMatrix
      by_cases h : y = Fin.cons (α := fun _ => a) x i (π 0)
      · rw [if_pos ((huv j₀).mpr ⟨h, rfl⟩), if_pos h, mul_one]
      · rw [if_neg (fun H => h ((huv j₀).mp H).1), if_neg h, mul_zero]
    · intro j _ hj
      simp [permMatrix, huv, hj]
    · simp
  simp_rw [hm]
  let p := (Equiv.Perm.decomposeFin π).1
  let e := (Equiv.Perm.decomposeFin π).2
  have hπ : Equiv.Perm.decomposeFin.symm (p, e) = π := Equiv.symm_apply_apply _ _
  have hp₀ : π 0 = p := by rw [← hπ, Equiv.Perm.decomposeFin_symm_apply_zero]
  have hpS (t : Fin n) : π t.succ = Equiv.swap 0 p (e t).succ := by rw [← hπ, Equiv.Perm.decomposeFin_symm_apply_succ]
  have hpFormula : ∀ t : Fin n, π t.succ = Equiv.swap 0 p (e t).succ := hpS
  rw [hp₀]
  revert hpFormula
  refine Fin.cases ?_ (fun k => ?_) p
  · intro hperm
    by_cases hxy : x = y
    · subst y
      have he (i : Fin n → a) : (∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) * conj (u (i t))) =
          ∏ t, normalize (i t) := by
        have hv : ∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) = ∏ t, u (i t) := by
          simp only [hperm, Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
          exact Equiv.prod_comp e (fun t => u (i t))
        simp only [Finset.prod_mul_distrib, normalize, hv]
      simp only [Fin.cons_zero, ↓reduceIte, he]
      rw [← Fintype.prod_sum, hnorm, Finset.prod_const_one]
    · simp [hxy, Ne.symm hxy]
  · intro hperm
    simp only [Fin.succ_ne_zero, if_false, Fin.cons_succ]
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      have hprod (i : Fin (m+1) → a) (hy : y = i k) :
          (∏ t : Fin (m+1), u ((Fin.cons (α := fun _ => a) x i) (π t.succ)) * conj (u (i t))) =
            u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) := by
        simp only [hperm, Finset.prod_mul_distrib]
        rw [Equiv.prod_comp e (fun t => u (Fin.cons (α := fun _ => a) x i (Equiv.swap 0 k.succ t.succ)))]
        have hg (t : Fin (m+1)) : Fin.cons (α := fun _ => a) x i (Equiv.swap 0 k.succ t.succ) = (Function.update i k x) t := by
          by_cases ht : t = k
          · subst t
            simp [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using ht), Fin.cons_succ,
              Function.update_of_ne ht]
        simp_rw [hg]
        rw [Fin.prod_univ_succAbove (fun t => u (Function.update i k x t)) k,
          Fin.prod_univ_succAbove (fun t => conj (u (i t))) k, Function.update_self, ← hy]
        simp only [Function.update_of_ne (Fin.succAbove_ne _ _), normalize, Finset.prod_mul_distrib]
        ring
      have hreplace (i : Fin (m+1) → a) :
          (if y = i k then ∏ t : Fin (m+1), u ((Fin.cons (α := fun _ => a) x i) (π t.succ)) * conj (u (i t)) else 0) =
            if y = i k then u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) else 0 := by
        split_ifs with hi
        · exact hprod i hi
        · rfl
      simp_rw [hreplace]
      let E := Fin.insertNthEquiv (fun _ : Fin (m+1) => a) k
      rw [← Equiv.sum_comp E (fun i => if y = i k then
        u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) else 0)]
      simp only [E, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, ← Finset.mul_sum, ← Fintype.prod_sum, hnorm, Finset.prod_const_one, mul_one]
      · intro v _ hv
        simp [Ne.symm hv]
      · simp





private theorem perm_weight_sum (n : ℕ) (a b : ℂ) :
    (∑ π : Equiv.Perm (Fin (n+1)), if π 0 = 0 then a else b) =
      (n.factorial : ℂ) * (a + (n : ℂ) * b) := by
  classical
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm (fun π => if π 0 = 0 then a else b)]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem weight_normalizer {d n : ℕ} (hd : 0 < d) :
    (symDimension d n : ℂ) * (1 / (∏ j : Fin n, (d + (j : ℕ) : ℂ))) * n.factorial = 1 := by
  have hprod : (∏ j : Fin n, (d + (j : ℕ) : ℂ)) = ↑(d.ascFactorial n) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    push_cast
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ => (d : ℂ) + (j : ℂ)) n
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul]
  simp only [symDimension, Nat.add_comm n d]
  have hchoose : 0 < (d + n - 1).choose n := Nat.choose_pos (by omega)
  have hcn : ((d + n - 1).choose n : ℂ) ≠ 0 := by exact_mod_cast hchoose.ne'
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp





private theorem moment_overlap_next {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (x y : a)
    (hint : ∀ i j : Fin (n+1) → a,
      Integrable (fun v => tensorPower (n+1) (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin (n+1) → a,
      (∫ v, tensorPower (n+1) (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix (n+1) π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) * MixedCloning.Optimal.pure v x y ∂μ) =
      (1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial *
        ((if x = y then 1 else 0) + (n : ℂ) * MixedCloning.Optimal.pure u x y) := by
  classical
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  let J (v : a → ℂ) (i j : Fin n → a) := tensorPower (n+1) (MixedCloning.Optimal.pure v)
    (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) * MixedCloning.Optimal.pure v x y =
      ∑ i, ∑ j, f i j * J v i j := by
    rw [overlap_pow_expand n u v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [J, f, tensorPower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hi (i j : Fin n → a) : Integrable (fun v => f i j * J v i j) μ :=
    (hint _ _).const_mul _
  let c := 1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, J, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i)
    (Fin.cons (α := fun _ => a) y j))) = _
  let P (π : Equiv.Perm (Fin (n+1))) (i j : Fin n → a) :=
    permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)
  change (∑ i, ∑ j, f i j * (c * ∑ π, P π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, P π i j) = c * ∑ π, f i j * P π i j := by
    rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * P π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * P π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * P π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin (n+1))) :
          (∑ i, ∑ j, f i j * P π i j) = if π 0 = 0 then (if x = y then 1 else 0) else u x * conj (u y) :=
        slot_perm_sum n u hu x y π
      simp_rw [hsumπ, perm_weight_sum n, MixedCloning.Optimal.pure]
      ring





private theorem moment_overlap {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u)
    (hint : ∀ i j : Fin n → a,
      Integrable (fun v => tensorPower n (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin n → a,
      (∫ v, tensorPower n (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix n π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) ∂μ) =
      (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial := by
  classical
  let c := 1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i, ∑ j, f i j * tensorPower n (MixedCloning.Optimal.pure v) i j := overlap_pow_expand n u v
  have hi (i j : Fin n → a) : Integrable
      (fun v => f i j * tensorPower n (MixedCloning.Optimal.pure v) i j) μ := (hint _ _).const_mul _
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix n π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, permMatrix n π i j) =
      c * ∑ π, f i j * permMatrix n π i j := by rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * permMatrix n π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * permMatrix n π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * permMatrix n π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin n)) : (∑ i, ∑ j, f i j * permMatrix n π i j) = 1 :=
        column_perm_sum n u hu π
      simp only [hsumπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, c]

private theorem weighted_gps_mean {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (hn : 0 < n) (hd : 0 < Fintype.card a) (u : a → ℂ) (hu : IsUnitVec u) (x y : a)
    (hHint : ∀ m (i j : Fin m → a), Integrable
      (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) μ)
    (hHM : ∀ m (i j : Fin m → a),
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j) :
    ∫ v, (hayashiWeight n u v : ℂ) * gpsEst n v x y ∂μ = MixedCloning.Optimal.pure u x y := by
  let D := Fintype.card a
  let W := fun v : a → ℂ => (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ)
  let P := fun v : a → ℂ => MixedCloning.Optimal.pure v x y
  let I := (1 : Matrix a a ℂ) x y
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have hW : Integrable W μ := by
    simp_rw [W, overlap_pow_expand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hHint _ i j).const_mul (f i j)
  have hWP : Integrable (fun v => W v * P v) μ := by
    have he (v : a → ℂ) : W v * P v = ∑ i, ∑ j, f i j * tensorPower (n+1)
        (MixedCloning.Optimal.pure v) (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j) := by
      dsimp only [W]
      rw [overlap_pow_expand, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, tensorPower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, P]
      ring
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hHint _ _ _).const_mul _
  have he (v : a → ℂ) : (hayashiWeight n u v : ℂ) * gpsEst n v x y =
      ((symDimension D n : ℂ) * ((D + n : ℂ) / n)) * (W v * P v) -
        ((symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I)) * W v := by
    simp only [hayashiWeight, gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast, P, W, D, I]
    ring
  simp_rw [he]
  rw [integral_sub (hWP.const_mul _) (hW.const_mul _), integral_const_mul, integral_const_mul]
  have H1 := moment_overlap n u hu (hHint n) (hHM n)
  have H2 := moment_overlap_next n u hu x y (hHint (n+1)) (hHM (n+1))
  change (∫ v, W v ∂μ) = _ at H1
  change (∫ v, W v * P v ∂μ) = _ at H2
  rw [H1, H2]
  have hprod : (∏ j : Fin (n+1), (D + (j : ℕ) : ℂ)) =
      (∏ j : Fin n, (D + (j : ℕ) : ℂ)) * (D + n : ℂ) := by
    rw [Fin.prod_univ_castSucc]
    simp
  change _ = MixedCloning.Optimal.pure u x y
  rw [show (if x = y then (1 : ℂ) else 0) = I from Matrix.one_apply.symm, hprod]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hDn : (D + n : ℂ) ≠ 0 := by exact_mod_cast (show D + n ≠ 0 by omega)
  have hP : (∏ j : Fin n, (D + (j : ℕ) : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (show D + j.val ≠ 0 by omega)
  have hnormal := weight_normalizer (n := n) hd
  change (symDimension D n : ℂ) * (1 / (∏ j : Fin n, (D + (j : ℕ) : ℂ))) * n.factorial = 1 at hnormal
  let K : ℂ := ∏ j : Fin n, (D + (j : ℕ) : ℂ)
  change (symDimension D n : ℂ) * (1 / K) * n.factorial = 1 at hnormal
  change (symDimension D n : ℂ) * ((D + n : ℂ) / n) *
      (1 / (K * (D + n : ℂ)) * n.factorial * (I + (n : ℂ) * MixedCloning.Optimal.pure u x y)) -
      ((symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I)) * (1 / K * n.factorial) = _
  have hfactor : ∀ J : ℂ,
      (symDimension D n : ℂ) * ((D + n : ℂ) / n) * (1 / (K * (D + n : ℂ)) * n.factorial * J) =
      ((symDimension D n : ℂ) * (1 / K) * n.factorial) * (J / n) := by
    intro J
    have : K ≠ 0 := hP
    field_simp
  rw [hfactor, hnormal, one_mul, show (symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I) * (1 / K * n.factorial) =
    ((symDimension D n : ℂ) * (1 / K) * n.factorial) * (I / n) by ring, hnormal, one_mul]
  field_simp
  ring





private theorem purification_dims {d r : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    {ψ : Fin d × Fin r → ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) (hψ : IsPurification ρ ψ) :
    0 < d ∧ 0 < r := by
  constructor
  · by_contra! hd
    have : d = 0 := by omega
    subst d
    simpa [Matrix.trace] using hρ.2
  · by_contra! hr
    have : r = 0 := by omega
    subst r
    have hzero : ρ = 0 := by
      rw [← hψ]
      ext i j
      simp [ptrace2]
    have htrace := hρ.2
    rw [hzero, Matrix.trace_zero] at htrace
    exact zero_ne_one htrace

private theorem ptrace2_rotPurif {d r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    (ψ : Fin d × Fin r → ℂ) :
    ptrace2 (MixedCloning.Optimal.pure (rotPurif U ψ)) =
      ptrace2 (MixedCloning.Optimal.pure ψ) := by
  let V : Matrix (Fin r) (Fin r) ℂ := U
  have hU : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  ext i j
  change (∑ z, (∑ k, V z k * ψ (i,k)) * conj (∑ l, V z l * ψ (j,l))) =
    ∑ k, ψ (i,k) * conj (ψ (j,k))
  have hentry (l k : Fin r) : (∑ z, conj (V z l) * V z k) = (1 : Matrix (Fin r) (Fin r) ℂ) l k := by
    change (Vᴴ * V) l k = _
    rw [hU]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ l, ∑ k, (∑ z, conj (V z l) * V z k) * (ψ (i,k) * conj (ψ (j,l))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ k, ∑ l, (∑ z, conj (V z l) * V z k) * (ψ (i,k) * conj (ψ (j,l))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [hentry, Matrix.one_apply_eq, one_mul]
      · intro l _ hlk
        rw [hentry, Matrix.one_apply_ne hlk, zero_mul]
      · simp

private theorem purification_unit {d r : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    {ψ : Fin d × Fin r → ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) (hψ : IsPurification ρ ψ) :
    IsUnitVec ψ := by
  have h := congrArg Complex.re hρ.2
  rw [← hψ] at h
  change (∑ i : Fin d, ∑ z : Fin r, ψ (i,z) * conj (ψ (i,z))).re = _ at h
  simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.one_re] at h
  rw [IsUnitVec, Fintype.sum_prod_type]
  exact h





private def firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a)
    (U : Matrix.unitaryGroup (Fin (Fintype.card a)) ℂ) : a → ℂ :=
  fun x => (U : Matrix (Fin (Fintype.card a)) (Fin (Fintype.card a)) ℂ) (Fintype.equivFin a x) ⟨0, h⟩

private theorem continuous_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    Continuous (firstColumn h) :=
  continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _

private theorem unifPure_eq_map_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    unifPure a = (haar (Fintype.card a)).map (firstColumn h) := by
  rw [unifPure, dif_pos h]
  congr 1
  funext U x
  simp [firstColumn, Matrix.col]

private theorem continuous_hayashiWeight {X a : Type} [TopologicalSpace X] [Fintype a]
    (n : ℕ) {u v : X → a → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => hayashiWeight n (u x) (v x)) := by
  unfold hayashiWeight
  exact continuous_const.mul ((hv.star.dotProduct hu).norm.pow _)

private theorem continuous_rotPurif {d r : ℕ} (ψ : Fin d × Fin r → ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ => rotPurif U ψ) := by
  apply continuous_pi
  intro i
  unfold rotPurif
  exact continuous_finsetSum _ fun j _ => (continuous_subtype_val.matrix_elem _ _).mul continuous_const

private theorem continuous_gpsEst_entry {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (x y : a) : Continuous (fun v : a → ℂ => gpsEst n v x y) := by
  simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
  fun_prop

private theorem continuous_mixEst_entry {d r : ℕ} (n : ℕ) (x y : Fin d) :
    Continuous (fun v : Fin d × Fin r → ℂ => mixEst n v x y) := by
  change Continuous (fun v : Fin d × Fin r → ℂ => ∑ z : Fin r, gpsEst n v (x,z) (y,z))
  exact continuous_finsetSum _ fun z _ => continuous_gpsEst_entry n (x,z) (y,z)

private theorem weighted_gps_integrable {a : Type} [Fintype a] [DecidableEq a]
    (h : 0 < Fintype.card a) (n : ℕ) (u : a → ℂ) (x y : a) :
    Integrable (fun v => (hayashiWeight n u v : ℂ) * gpsEst n v x y) (unifPure a) := by
  rw [unifPure_eq_map_firstColumn h]
  have hc := (Complex.continuous_ofReal.comp (continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id)).mul
    (continuous_gpsEst_entry n x y)
  apply (integrable_map_measure hc.aestronglyMeasurable (continuous_firstColumn h).measurable.aemeasurable).mpr
  exact (hc.comp (continuous_firstColumn h)).integrable_of_hasCompactSupport isClosed_closure.isCompact

private theorem unitary_measure_eq (d : ℕ) :
    MixedCloning.Optimal.unitaryMeasurable d = (Subtype.instMeasurableSpace :
      MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)) := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
  have hB : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.borelSpace _
  exact hB.measurable_eq.symm

private theorem cast_probability {G : Type} {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hp : @IsProbabilityMeasure G s μ) :
    @IsProbabilityMeasure G t (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hp

private theorem cast_invariant {G : Type} [Mul G] {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hi : @Measure.IsMulLeftInvariant G s _ μ) :
    @Measure.IsMulLeftInvariant G t _ (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hi

private theorem map_cast_measure {G H : Type} [MeasurableSpace H] {s t : MeasurableSpace G}
    (h : s = t) (μ : @Measure G s) (g : G → H) :
    @Measure.map G H t _ g (cast (congrArg (fun m => @Measure G m) h) μ) =
      @Measure.map G H s _ g μ := by
  subst t
  rfl

private def normalizedHaarBasis (d : ℕ) : IncoherentPurity.Adaptive.HaarBasis d where
  law := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
    (unitary_measure_eq d)) (haar d)
  probability := cast_probability (unitary_measure_eq d) (haar d) (haarProbability d)
  invariant U := by
    have h : Measure.IsMulLeftInvariant (haar d) := by unfold haar; infer_instance
    let μ' := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
      (unitary_measure_eq d)) (haar d)
    let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
    have : Measure.IsMulLeftInvariant μ' := cast_invariant (unitary_measure_eq d) (haar d) h
    exact map_mul_left_eq_self μ' U

private theorem transportHaarMoments
    (hHaar : ∀ {d : ℕ} (_hd : 0 < d) (H : IncoherentPurity.Adaptive.HaarBasis d) (r : ℕ),
      (∀ i j, Integrable (fun v => IncoherentPurity.Adaptive.tensorPower
        (IncoherentPurity.Adaptive.outer v) r i j) (IncoherentPurity.Adaptive.pureHaar H)) ∧
      (Matrix.of fun i j => ∫ v, IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) r i j
        ∂IncoherentPurity.Adaptive.pureHaar H) =
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),
          IncoherentPurity.Adaptive.permutationOp d r π)
    {a : Type} [Fintype a] (hd : 0 < Fintype.card a) (m : ℕ) (i j : Fin m → a) :
      Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) (unifPure a) ∧
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂unifPure a) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j := by
  classical
  let D := Fintype.card a
  let e := Fintype.equivFin a
  let vMap := fun v : Fin D → ℂ => fun x : a => v (e x)
  have hvMap : Measurable vMap := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let ν := IncoherentPurity.Adaptive.pureHaar (normalizedHaarBasis D)
  have hν : unifPure a = ν.map vMap := by
    unfold ν IncoherentPurity.Adaptive.pureHaar
    rw [dif_pos hd, unifPure, dif_pos hd]
    dsimp only [normalizedHaarBasis]
    rw [map_cast_measure (unitary_measure_eq D)]
    rw [Measure.map_map hvMap]
    · congr 1
      funext U x
      simp [vMap, e, Matrix.col]
    · exact (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _).measurable
  obtain ⟨hInt, hEq⟩ := hHaar hd (normalizedHaarBasis D) m
  have hf (v : Fin D → ℂ) : tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j =
      IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) m (e ∘ i) (e ∘ j) := rfl
  have hm : Measurable (fun v : a → ℂ => tensorPower m (MixedCloning.Optimal.pure v) i j) := by
    simp only [tensorPower, MixedCloning.Optimal.pure]
    fun_prop
  rw [hν]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hvMap.aemeasurable).mpr ?_, ?_⟩
  · change Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j) ν
    simp_rw [hf]
    exact hInt (e ∘ i) (e ∘ j)
  · rw [integral_map hvMap.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hf]
    have hentry := congrFun (congrFun hEq (e ∘ i)) (e ∘ j)
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_prod, Complex.ofReal_add,
      Complex.ofReal_natCast] at hentry
    rw [hentry]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hperm : (e ∘ i) = (e ∘ j) ∘ π.symm ↔ i = j ∘ π.symm := by
      constructor
      · intro h
        funext t
        exact e.injective (congrFun h t)
      · rintro rfl
        rfl
    simp [IncoherentPurity.Adaptive.permutationOp, permMatrix, hperm]





private theorem isSubGamma_map_iff {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {X : β → ℝ} (hX : Measurable X) (v c : ℝ) :
    IsSubGamma (μ.map f) X v c ↔ IsSubGamma μ (X ∘ f) v c := by
  have hmean : (∫ x, X x ∂μ.map f) = ∫ x, (X ∘ f) x ∂μ :=
    integral_map hf.aemeasurable hX.aestronglyMeasurable
  unfold IsSubGamma
  rw [Measure.isProbabilityMeasure_map_iff hf.aemeasurable,
    integrable_map_measure hX.aestronglyMeasurable hf.aemeasurable, hmean]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro _
  have hm : Measurable (fun x => Real.exp (t * (X x - ∫ x, (X ∘ f) x ∂μ))) :=
    (measurable_const.mul (hX.sub measurable_const)).exp
  rw [integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hm.aestronglyMeasurable]
  rfl

private theorem isSubGamma_compProd {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {X : β → ℝ} (hX : Measurable X) {v c m : ℝ}
    (hsub : ∀ a, IsSubGamma (κ a) X v c) (hmean : ∀ a, ∫ x, X x ∂κ a = m)
    (hInt : Integrable (fun p : α × β => X p.2) (μ ⊗ₘ κ)) :
    IsSubGamma (μ ⊗ₘ κ) (fun p => X p.2) v c := by
  refine ⟨inferInstance, hInt, fun t ht => ?_⟩
  have he : (∫ p, X p.2 ∂(μ ⊗ₘ κ)) = m := by
    rw [Measure.integral_compProd hInt]
    simp_rw [hmean, integral_const, probReal_univ, one_smul]
  rw [he]
  let g : β → ℝ := fun x => Real.exp (t * (X x - m))
  let B := Real.exp (v * t^2 / (2 * (1 - c * |t|)))
  have hg : Measurable g := (measurable_const.mul (hX.sub measurable_const)).exp
  have hbound (a : α) : Integrable g (κ a) ∧ (∫ x, g x ∂κ a) ≤ B := by
    have h := (hsub a).2.2 t ht
    rw [hmean a] at h
    exact h
  have hnorm (a : α) : (∫ x, ‖g x‖ ∂κ a) = ∫ x, g x ∂κ a := by
    simp only [g, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hnon (a : α) : 0 ≤ ∫ x, ‖g x‖ ∂κ a := integral_nonneg fun _ => norm_nonneg _
  have hmeasNorm : Measurable (fun a => ∫ x, ‖g x‖ ∂κ a) := (hg.norm.stronglyMeasurable.integral_kernel).measurable
  have hcomp : Integrable (fun p : α × β => g p.2) (μ ⊗ₘ κ) := by
    apply (Measure.integrable_compProd_iff (hg.comp measurable_snd).aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun a => (hbound a).1, ?_⟩
    exact (integrable_const B).mono' hmeasNorm.aestronglyMeasurable <| Filter.Eventually.of_forall fun a => by
      change |∫ x, ‖g x‖ ∂κ a| ≤ B
      rw [abs_of_nonneg (hnon a), hnorm]
      exact (hbound a).2
  refine ⟨hcomp, ?_⟩
  change (∫ p, g p.2 ∂(μ ⊗ₘ κ)) ≤ B
  rw [Measure.integral_compProd hcomp]
  have hint : Integrable (fun a => ∫ x, g x ∂κ a) μ := hcomp.integral_compProd
  calc
    _ ≤ ∫ _a : α, B ∂μ := integral_mono hint (integrable_const _) fun a => (hbound a).2
    _ = _ := by simp [probReal_univ]



private theorem weighted_gps_unbiased {a : Type} [Fintype a] [DecidableEq a]
    (hD : 0 < Fintype.card a) (n : ℕ) (hn : 0 < n) (u : a → ℂ) (hu : IsUnitVec u) (x y : a) :
    (∫ v, (hayashiWeight n u v : ℂ) * gpsEst n v x y ∂unifPure a) =
      MixedCloning.Optimal.pure u x y := by
  have hM := transportHaarMoments @HKOT23.BHH.local_haar_moments hD
  exact weighted_gps_mean n hn hD u hu x y (fun m i j => (hM m i j).1) (fun m i j => (hM m i j).2)

private theorem hayashi_mean_rtr {a : Type} [Fintype a] [DecidableEq a]
    (hD : 0 < Fintype.card a) (n : ℕ) (hn : 0 < n) (u : a → ℂ) (hu : IsUnitVec u)
    (A : Matrix a a ℂ) :
    (∫ v, rtr (A * gpsEst n v) ∂hayashiLaw n u) = rtr (A * MixedCloning.Optimal.pure u) := by
  have hc : Continuous (fun v => hayashiWeight n u v) :=
    continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id
  have hpos (v) : 0 ≤ hayashiWeight n u v := by unfold hayashiWeight; positivity
  let μ := unifPure a
  let J : a → a → (a → ℂ) → ℂ := fun i j v =>
    A i j * ((hayashiWeight n u v : ℂ) * gpsEst n v j i)
  have hInt (i j) : Integrable (J i j) μ := (weighted_gps_integrable hD n u j i).const_mul _
  unfold hayashiLaw
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]
  have htrace (v : a → ℂ) : hayashiWeight n u v * rtr (A * gpsEst n v) =
      RCLike.re (∑ i, ∑ j, J i j v) := by
    change _ = (∑ i, ∑ j, J i j v).re
    simp only [rtr, Matrix.trace, Matrix.diag, Matrix.mul_apply, J]
    rw [← show ((hayashiWeight n u v : ℂ) * (∑ i : a, ∑ j : a, A i j * gpsEst n v j i)).re =
      hayashiWeight n u v * (∑ i : a, ∑ j : a, A i j * gpsEst n v j i).re by
      simp [Complex.mul_re]]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [htrace]
  change (∫ p, RCLike.re (∑ i, ∑ j, J i j p) ∂μ) = _
  rw [integral_re (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
  apply congrArg Complex.re
  change (∑ i : a, ∫ p, ∑ j : a, J i j p ∂μ) = ∑ i : a, ∑ j : a, A i j * MixedCloning.Optimal.pure u j i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hInt i j)]
  exact Finset.sum_congr rfl fun j _ => by
    change (∫ p, A i j * ((hayashiWeight n u p : ℂ) * gpsEst n p j i) ∂μ) = _
    rw [integral_const_mul, weighted_gps_unbiased hD n hn u hu]

private theorem conditional_subgamma {d r n : ℕ} (hn : 0 < n) (hD : 0 < Fintype.card (Fin d × Fin r))
    (O : Matrix (Fin d) (Fin d) ℂ) (hOh : O.IsHermitian) (hOn : opNorm O ≤ 1)
    (u : Fin d × Fin r → ℂ) (hu : IsUnitVec u) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsPurification ρ u) :
    let X := fun v => rtr (O * mixEst n v)
    let p := (2 * r * rtr (O * O) + 4 * n * rtr (O * O * ρ)) / (n : ℝ)^2
    (O.PosSemidef → IsSubGamma (hayashiLaw n u) X p (1/n : ℝ)) ∧
    IsSubGamma (hayashiLaw n u) X (2 * p) (2 * (1/n : ℝ)) := by
  let a := Fin d × Fin r
  let D := Fintype.card a
  let e := (Fintype.equivFin a).symm
  let f := fun v : a → ℂ => v ∘ e
  let K := O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
  let B := K.submatrix e e
  have hKh : K.IsHermitian := by
    unfold K Matrix.IsHermitian
    rw [conjTranspose_kronecker, hOh.eq, conjTranspose_one]
  have hBh : B.IsHermitian := hKh.submatrix e
  have hBn : opNorm B ≤ 1 := opNorm_submatrix_le e K hKh (opNorm_kron_one_le O hOh hOn)
  have hBu : IsUnitVec (f u) := by
    unfold IsUnitVec at hu ⊢
    exact (Equiv.sum_comp e (fun i => ‖u i‖ ^ 2)).trans hu
  let Y := fun v : Fin D → ℂ => rtr (B * gpsEst n v)
  have hY : Measurable Y := (Complex.continuous_re.comp
    ((continuous_const.matrix_mul (continuous_matrix fun i j => continuous_gpsEst_entry n i j)).matrix_trace)).measurable
  have hYX : Y ∘ f = fun v => rtr (O * mixEst n v) := by
    funext v
    exact ptrace2_gps_reindex D n e O v
  have hlaw : (hayashiLaw n u).map f = hayashiLaw n (f u) := hayashiLaw_map_relabel hD n u
  have htr : rtr (B * B) = (r : ℝ) * rtr (O * O) :=
    (submatrix_commutes_rtr_square e K).trans (rtr_kron_square O)
  have htρ : rtr (B * B * MixedCloning.Optimal.pure (f u)) = rtr (O * O * ρ) :=
    rtr_square_purif_reindex e O u ρ hρ
  have hv : (2 * rtr (B * B) + 4 * n * rtr (B * B * MixedCloning.Optimal.pure (f u))) / (n : ℝ)^2 =
      (2 * r * rtr (O * O) + 4 * n * rtr (O * O * ρ)) / (n : ℝ)^2 := by rw [htr, htρ]; ring
  have htransfer (v c : ℝ) (hh : IsSubGamma (hayashiLaw n (f u)) Y v c) :
      IsSubGamma (hayashiLaw n u) (fun v => rtr (O * mixEst n v)) v c := by
    rw [← hYX]
    apply (isSubGamma_map_iff _ continuous_relabel.measurable hY _ _).mp
    rw [hlaw]
    exact hh
  obtain ⟨hp, hh⟩ := proposition_4_1 D n hD hn (f u) hBu B hBn
  constructor
  · intro hO
    have hBp : B.PosSemidef := submatrix_posSemidef e K (hO.kronecker (Matrix.PosSemidef.one))
    exact htransfer _ _ (hv ▸ hp hBp)
  · exact htransfer _ _ (by rw [← hv]; exact hh hBh)

private theorem conditional_rtr_mean {d r n : ℕ} (hn : 0 < n)
    (hD : 0 < Fintype.card (Fin d × Fin r)) (O : Matrix (Fin d) (Fin d) ℂ)
    (u : Fin d × Fin r → ℂ) (hu : IsUnitVec u) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsPurification ρ u) :
    (∫ v, rtr (O * mixEst n v) ∂hayashiLaw n u) = rtr (O * ρ) := by
  let K := O ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
  have h := hayashi_mean_rtr hD n hn u hu K
  have e (A : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) :
      rtr (K * A) = rtr (O * ptrace2 A) := trace_kron_ptrace O A
  simp_rw [e] at h
  unfold mixEst
  rwa [hρ] at h

private theorem mixJoint_integrable_of_continuous {d r : ℕ} (n : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ)
    (f : (Fin d × Fin r → ℂ) → ℝ) (hf : Continuous f) :
    Integrable (fun p => f p.2) (mixJoint d r n ψ) := by
  let a := Fin d × Fin r
  let c : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) → ℝ :=
    fun p => hayashiWeight n (rotPurif p.1 ψ) p.2
  let μ := haar r
  let ν := unifPure a
  let F : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) → ℝ := fun p => f p.2
  have hdim : 0 < Fintype.card a := by
    obtain ⟨hd, hr⟩ := purification_dims hρ hψ
    simp only [a, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hd hr
  have hc : Continuous c := continuous_hayashiWeight n ((continuous_rotPurif ψ).comp continuous_fst) continuous_snd
  have hF : Continuous F := hf.comp continuous_snd
  have hcpos (p) : 0 ≤ c p := by unfold c hayashiWeight; positivity
  change Integrable F ((μ.prod ν).withDensity fun p => ENNReal.ofReal (c p))
  have hc' : Measurable (fun p => ENNReal.ofReal (c p)) := hc.measurable.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul₀' hc'.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hcpos _), smul_eq_mul]
  have hF' : Continuous (fun p => c p * F p) := hc.mul hF
  have hprod : μ.prod ν = ((haar r).prod (haar (Fintype.card a))).map
      (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (continuous_firstColumn hdim).measurable,
      Measure.map_id, ← unifPure_eq_map_firstColumn hdim]
  rw [hprod]
  have hmap : Continuous (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
    continuous_id.prodMap (continuous_firstColumn hdim)
  have hm : Measurable (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
    measurable_id.prodMap (continuous_firstColumn hdim).measurable
  apply (integrable_map_measure hF'.aestronglyMeasurable hm.aemeasurable).mpr
  have hcont := (hF'.comp hmap).norm
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
  exact (integrable_const B).mono' (hF'.measurable.comp hm).aestronglyMeasurable <|
    Filter.Eventually.of_forall fun x => hB ⟨x, Set.mem_univ _, rfl⟩


end SpecBeyondKW.Proposition47

open SpecBeyondKW.Proposition47

open SpecBeyondKW

set_option maxHeartbeats 500000 in
private theorem SpecBeyondKW.proposition_4_7 (d r n : ℕ) (hn : 0 < n) (_hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀)
    (O : Matrix (Fin d) (Fin d) ℂ) (hOn : opNorm O ≤ 1) :
    let vpar : ℝ := (2 * r * rtr (O * O) + 4 * n * rtr (O * O * ρ)) / (n : ℝ)^2
    let c : ℝ := 1 / (n : ℝ)
    (O.PosSemidef → IsSubGamma (mixJoint d r n ψ₀) (fun p => rtr (O * mixEst n p.2)) vpar c) ∧
      (O.IsHermitian → IsSubGamma (mixJoint d r n ψ₀) (fun p => rtr (O * mixEst n p.2)) (2 * vpar) (2 * c)) := by
  let a := Fin d × Fin r
  let G := Matrix.unitaryGroup (Fin r) ℂ
  let ν := unifPure a
  let ϕ (U : G) (v : a → ℂ) := ENNReal.ofReal (hayashiWeight n (rotPurif U ψ₀) v)
  let κ : Kernel G (a → ℂ) := (Kernel.const G ν).withDensity ϕ
  let X := fun v : a → ℂ => rtr (O * mixEst n v)
  have hcontX : Continuous X := (Complex.continuous_re.comp
    ((continuous_const.matrix_mul (continuous_matrix fun i j => continuous_mixEst_entry n i j)).matrix_trace))
  have hϕ : Measurable (Function.uncurry ϕ) :=
    (continuous_hayashiWeight n ((continuous_rotPurif ψ₀).comp continuous_fst) continuous_snd).measurable.ennreal_ofReal
  have hκ (U : G) : κ U = hayashiLaw n (rotPurif U ψ₀) := by
    unfold κ hayashiLaw
    rw [Kernel.withDensity_apply _ hϕ, Kernel.const_apply]
  have hpdf (U : G) : IsPurification ρ (rotPurif U ψ₀) := (ptrace2_rotPurif U ψ₀).trans hψ₀
  have hD : 0 < Fintype.card a := by
    obtain ⟨hd, hr⟩ := purification_dims hρ hψ₀
    simp only [a, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hd hr
  have hcond (hOh : O.IsHermitian) (U : G) :=
    conditional_subgamma hn hD O hOh hOn _ (purification_unit hρ (hpdf U)) ρ (hpdf U)
  have hmean (U : G) : (∫ v, X v ∂κ U) = rtr (O * ρ) := by
    rw [hκ]
    exact conditional_rtr_mean hn hD O _ (purification_unit hρ (hpdf U)) ρ (hpdf U)
  have hInt : Integrable (fun p => X p.2) (mixJoint d r n ψ₀) :=
    mixJoint_integrable_of_continuous n ρ hρ ψ₀ hψ₀ X hcontX
  have htransfer (hOh : O.IsHermitian) (v c : ℝ) (hsub : ∀ U : G,
      IsSubGamma (hayashiLaw n (rotPurif U ψ₀)) X v c) :
      IsSubGamma (mixJoint d r n ψ₀) (fun p => X p.2) v c := by
    have : IsMarkovKernel κ := ⟨fun U => by rw [hκ]; exact (hcond hOh U).2.1⟩
    have hJoint : (haar r) ⊗ₘ κ = mixJoint d r n ψ₀ := by
      unfold κ
      rw [Measure.compProd_withDensity hϕ, Measure.compProd_const]
      rfl
    rw [← hJoint] at hInt ⊢
    apply isSubGamma_compProd (haar r) κ hcontX.measurable _ hmean hInt
    intro U
    rw [hκ]
    exact hsub U
  constructor
  · intro hOp
    exact htransfer hOp.isHermitian _ _ fun U => (hcond hOp.isHermitian U).1 hOp
  · intro hOh
    exact htransfer hOh _ _ fun U => (hcond hOh U).2

end

noncomputable section

open Matrix MeasureTheory Equiv ProbabilityTheory Set Metric Module RCLike InnerProductSpace
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace SpecBeyondKW.Theorem48

private lemma quarterSeparated_card {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset E) (hs : ∀ x ∈ s, ‖x‖ ≤ 1)
    (hsep : (s : Set E).Pairwise (fun x y => 1 / 4 ≤ dist x y)) :
    s.card ≤ 9 ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := 1 / 8
  let R : ℝ := 9 / 8
  have hδ : 0 < δ := by norm_num [δ]
  have hR : 0 < R := by norm_num [R]
  have hd : (s : Set E).PairwiseDisjoint (fun x => ball x δ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    have h := hsep hx hy hxy
    norm_num [δ] at h ⊢
    exact h
  have hcontain : (⋃ x ∈ s, ball x δ) ⊆ ball (0 : E) R := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    change δ + ‖x‖ ≤ R
    calc
      δ + ‖x‖ ≤ δ + 1 := add_le_add_right (hs x hx) _
      _ = R := by norm_num [δ, R]
  have h : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal (R ^ finrank ℝ E) * μ (ball 0 1) := by
    calc
      _ = μ (⋃ x ∈ s, ball x δ) := by
        rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) R) := measure_mono hcontain
      _ = _ := μ.addHaar_ball_of_pos _ hR
  have h' := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne).mp h
  have hr : (s.card : ℝ) * δ ^ finrank ℝ E ≤ R ^ finrank ℝ E := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] using
      ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) h'
  have hc := (le_div_iff₀ (pow_pos hδ _)).mpr hr
  rw [← div_pow, show R / δ = 9 by norm_num [R, δ]] at hc
  exact_mod_cast hc

private lemma sphere_quarter_net {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ s : Finset E, s.card ≤ 9 ^ finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧ ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1 / 4 := by
  classical
  let A := Metric.sphere (0 : E) 1
  let ε : ℝ≥0 := 1 / 4
  have hε : 2 * (ε / 2) = ε := by ring
  obtain ⟨C, _, hCf, hC⟩ := exists_finite_isCover_of_totallyBounded
    (ε := ε / 2) (by norm_num [ε]) (isCompact_sphere (0 : E) 1).totallyBounded
  have hP : packingNumber ε A ≠ ⊤ := by
    rw [← hε]
    exact ((packingNumber_two_mul_le_externalCoveringNumber _ _).trans_lt
      (hC.externalCoveringNumber_le_encard.trans_lt hCf.encard_lt_top)).ne
  let N := maximalSeparatedSet ε A
  have hN : N.Finite := Set.encard_ne_top_iff.mp ((encard_maximalSeparatedSet hP).trans_ne hP)
  have hNs : N ⊆ A := maximalSeparatedSet_subset
  have hNunit : ∀ x ∈ hN.toFinset, ‖x‖ = 1 := by
    intro x hx
    simpa [A, Metric.mem_sphere, dist_zero_right] using hNs (hN.mem_toFinset.mp hx)
  have hNsep : Metric.IsSeparated ε N := isSeparated_maximalSeparatedSet
  refine ⟨hN.toFinset, quarterSeparated_card _ (fun x hx => (hNunit x hx).le) ?_, hNunit, ?_⟩
  · intro x hx y hy hxy
    have hh := hNsep (hN.mem_toFinset.mp hx) (hN.mem_toFinset.mp hy) hxy
    change (ε : ℝ≥0∞) < edist x y at hh
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.coe_nonneg] at hh
    exact hh.le
  · intro x hx
    have hxA : x ∈ A := by simpa [A, Metric.mem_sphere, dist_zero_right] using hx
    obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hP hxA
    refine ⟨y, hN.mem_toFinset.mpr hy, ?_⟩
    change edist x y ≤ (ε : ℝ≥0∞) at hxy
    rw [← ENNReal.ofReal_coe_nnreal, edist_le_ofReal ε.coe_nonneg] at hxy
    exact hxy

private lemma symmetric_norm_le_of_net {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (T : E →L[𝕜] E) (hT : T.IsSymmetric) (N : Finset E)
    (hN : ∀ y ∈ N, ‖y‖ = 1)
    (hcover : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, dist x y ≤ 1 / 4)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ y ∈ N, |T.reApplyInnerSelf y| ≤ b) : ‖T‖ ≤ 2 * b := by
  have hbil (u v : E) : |re (inner 𝕜 (T u) v)| ≤ ‖T‖ * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖inner 𝕜 (T u) v‖ := abs_re_le_norm _
      _ ≤ ‖T u‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg _)
  have hu (x : E) (hx : ‖x‖ = 1) : |T.reApplyInnerSelf x| ≤ b + ‖T‖ / 2 := by
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    rw [dist_eq_norm] at hxy
    have hdiff : T.reApplyInnerSelf x - T.reApplyInnerSelf y =
        re (inner 𝕜 (T (x - y)) x) + re (inner 𝕜 (T y) (x - y)) := by
      simp only [ContinuousLinearMap.reApplyInnerSelf_apply, map_sub, inner_sub_left,
        inner_sub_right, map_sub]
      ring
    have H1 := hbil (x - y) x
    have H2 := hbil y (x - y)
    rw [hx, mul_one] at H1
    rw [hN y hy, mul_one] at H2
    have hsmall := mul_le_mul_of_nonneg_left hxy (norm_nonneg T)
    calc
      _ = |T.reApplyInnerSelf y + (T.reApplyInnerSelf x - T.reApplyInnerSelf y)| := by ring_nf
      _ ≤ |T.reApplyInnerSelf y| + |T.reApplyInnerSelf x - T.reApplyInnerSelf y| := abs_add_le ..
      _ ≤ b + (|re (inner 𝕜 (T (x - y)) x)| + |re (inner 𝕜 (T y) (x - y))|) := by
        rw [hdiff]
        exact add_le_add (hbound y hy) (abs_add_le ..)
      _ ≤ b + ‖T‖ / 2 := by linarith only [H1, H2, hsmall]
  have hall (x : E) : |T.rayleighQuotient x| ≤ b + ‖T‖ / 2 := by
    by_cases hx : x = 0
    · rw [hx, T.rayleighQuotient_apply_zero, abs_zero]
      positivity
    let c : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
    have hc : c ≠ 0 := by simp [c, hx]
    have hx' : ‖c • x‖ = 1 := by
      rw [norm_smul, show ‖c‖ = ‖x‖⁻¹ by simp [c],
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hunit := hu (c • x) hx'
    rwa [← T.rayleigh_smul x hc, ContinuousLinearMap.rayleighQuotient, hx', one_pow, div_one]
  have hnorm : ‖T‖ ≤ b + ‖T‖ / 2 := by
    exact (T.norm_eq_iSup_rayleighQuotient hT).trans_le (ciSup_le hall)
  linarith only [hnorm]

private lemma subgamma_cardinal_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {n d : ℝ} (hn : 0 < n) (hd : 0 ≤ d)
    (h : IsSubGamma μ X (36 * d / n ^ 2) (2 / n)) :
    μ {p | 216 * d / n ≤ |X p - ∫ q, X q ∂μ|} ≤ ENNReal.ofReal (2 * Real.exp (-50 * d)) := by
  have := h.1
  let Y : Ω → ℝ := fun p => X p - ∫ q, X q ∂μ
  let δ := 216 * d / n
  let t := n / 4
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : 2 / n * t = 1 / 2 := by dsimp [t]; field_simp; ring
  have hplus := h.2.2 t (by rw [abs_of_pos ht, hsmall]; norm_num)
  have hminus := h.2.2 (-t) (by rw [abs_neg, abs_of_pos ht, hsmall]; norm_num)
  have harg : -t * δ + (36 * d / n ^ 2) * t ^ 2 / (2 * (1 - 2 / n * t)) ≤ -50 * d := by
    rw [hsmall]
    have he : -t * δ + (36 * d / n ^ 2) * t ^ 2 / (2 * (1 - 1 / 2)) =
        -(207 / 4) * d := by
      dsimp [t, δ]
      field_simp
      ring
    rw [he]
    linarith only [hd]
  have hup : μ {p | δ ≤ Y p} ≤ ENNReal.ofReal (Real.exp (-50 * d)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (-t * δ) * mgf Y μ t := measure_ge_le_exp_mul_mgf δ ht.le hplus.1
      _ ≤ Real.exp (-t * δ) * Real.exp ((36 * d / n ^ 2) * t ^ 2 / (2 * (1 - 2 / n * t))) := by
        exact mul_le_mul_of_nonneg_left (by simpa only [mgf, abs_of_pos ht] using hplus.2)
          (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr harg
  have hdown : μ {p | Y p ≤ -δ} ≤ ENNReal.ofReal (Real.exp (-50 * d)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (-(-t) * (-δ)) * mgf Y μ (-t) := measure_le_le_exp_mul_mgf (-δ) (neg_nonpos.mpr ht.le) hminus.1
      _ ≤ Real.exp (-t * δ) * Real.exp ((36 * d / n ^ 2) * t ^ 2 / (2 * (1 - 2 / n * t))) := by
        rw [neg_neg, mul_neg, ← neg_mul]
        exact mul_le_mul_of_nonneg_left (by simpa only [mgf, abs_neg, abs_of_pos ht, neg_sq] using hminus.2)
          (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr harg
  have heq : {p | 216 * d / n ≤ |Y p|} = {p | Y p ≤ -δ} ∪ {p | δ ≤ Y p} := by
    ext p
    change 216 * d / n ≤ |Y p| ↔ Y p ≤ -δ ∨ δ ≤ Y p
    rw [le_abs, le_neg, or_comm]
  change μ {p | 216 * d / n ≤ |Y p|} ≤ _
  rw [heq]
  calc
    _ ≤ μ {p | Y p ≤ -δ} + μ {p | δ ≤ Y p} := measure_union_le _ _
    _ ≤ _ := by rw [two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]; exact add_le_add hdown hup

private lemma concentration_budget (d : ℕ) (hd : 0 < d) :
    (9 : ℝ) ^ (2 * d) * (2 * Real.exp (-50 * (d : ℝ))) ≤ 0.01 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    convert Real.add_one_le_exp 1 using 1
    norm_num
  have hpow : (9 : ℝ) ^ (2 * d) ≤ Real.exp (10 * (d : ℝ)) := by
    rw [pow_mul, show (9 : ℝ)^2 = 81 by norm_num, mul_comm, Real.exp_nat_mul]
    gcongr
    calc
      (81 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (200 : ℝ) ≤ Real.exp 40 := by
    calc
      (200 : ℝ) ≤ (2 : ℝ)^40 := by norm_num
      _ ≤ (Real.exp 1)^40 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ Real.exp (10 * (d : ℝ)) * (2 * Real.exp (-50 * (d : ℝ))) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 2 * Real.exp (-40 * (d : ℝ)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 2 * Real.exp (-40) := by
      gcongr
      linarith only [hd']
    _ ≤ 0.01 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith only [h₂]

private lemma symmetric_op_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    (T : Ω → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (hT : ∀ p, (T p).IsSymmetric)
    (hMeas : ∀ y, Measurable fun p => (T p).reApplyInnerSelf y)
    (hTail : ∀ y, ‖y‖ = 1 →
      μ {p | 216 * (d : ℝ) / n ≤ |(T p).reApplyInnerSelf y|} ≤
        ENNReal.ofReal (2 * Real.exp (-50 * (d : ℝ)))) :
    ENNReal.ofReal 0.99 ≤ μ {p | ‖T p‖ ≤ 432 * (d : ℝ) / n} := by
  classical
  let E := EuclideanSpace ℂ (Fin d)
  obtain ⟨N, hcard, hN, hcover⟩ := sphere_quarter_net (E := E)
  have hdim : finrank ℝ E = 2 * d := by
    rw [finrank_real_of_complex]
    simp [E, finrank_euclideanSpace]
  rw [hdim] at hcard
  let B : E → Set Ω := fun y => {p | 216 * (d : ℝ) / n ≤ |(T p).reApplyInnerSelf y|}
  let bad := ⋃ y ∈ N, B y
  have hbad : MeasurableSet bad := Finset.measurableSet_biUnion N fun y _ =>
    measurableSet_le measurable_const (hMeas y).abs
  have hcap : μ bad ≤ ENNReal.ofReal 0.01 := by
    calc
      _ ≤ ∑ y ∈ N, μ (B y) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _y ∈ N, ENNReal.ofReal (2 * Real.exp (-50 * (d : ℝ))) :=
        Finset.sum_le_sum fun y hy => hTail y (hN y hy)
      _ = ENNReal.ofReal ((N.card : ℝ) * (2 * Real.exp (-50 * (d : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
      _ ≤ ENNReal.ofReal 0.01 := ENNReal.ofReal_le_ofReal <|
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans
          (concentration_budget d hd)
  have hgood : badᶜ ⊆ {p | ‖T p‖ ≤ 432 * (d : ℝ) / n} := by
    intro p hp
    have hb : 0 ≤ 216 * (d : ℝ) / n := by positivity
    have hNbound (y : E) (hy : y ∈ N) : |(T p).reApplyInnerSelf y| ≤ 216 * (d : ℝ) / n := by
      exact le_of_not_ge fun H => hp (mem_iUnion₂.mpr ⟨y, hy, H⟩)
    change ‖T p‖ ≤ _
    have hh := symmetric_norm_le_of_net (T p) (hT p) N hN hcover _ hb hNbound
    exact hh.trans_eq (by ring)
  calc
    _ = 1 - ENNReal.ofReal 0.01 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 0.01)]
      norm_num
    _ ≤ 1 - μ bad := tsub_le_tsub_left hcap _
    _ = μ badᶜ := (prob_compl_eq_one_sub hbad).symm
    _ ≤ _ := measure_mono hgood


open MixedCloning.Optimal Unitary

private theorem mixEst_isHermitian {d r : ℕ} (n : ℕ) (v : Fin d × Fin r → ℂ) :
    (mixEst n v).IsHermitian := by
  have hp : (pure v).IsHermitian := IsHermitian.ext fun i j => by
    simp [MixedCloning.Optimal.pure, mul_comm]
  have hGPS : (gpsEst n v).IsHermitian := by
    unfold gpsEst
    exact (hp.smul (by simp [IsSelfAdjoint])).sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  refine IsHermitian.ext fun i j => ?_
  change star (∑ z : Fin r, gpsEst n v (j, z) (i, z)) = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun z _ => hGPS.apply (i, z) (j, z)

private def invSylvester {d : ℕ} (R : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ := fun i j => ((2 / (R i + R j) : ℝ) : ℂ) * M i j

private theorem invSylvester_isHermitian {d : ℕ} (R : Fin d → ℝ)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) : (invSylvester R M).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  change star (((2 / (R j + R i) : ℝ) : ℂ) * M j i) = ((2 / (R i + R j) : ℝ) : ℂ) * M i j
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hM.apply i j, add_comm (R j), mul_comm]

private theorem sylvester_inv {d : ℕ} (R : Fin d → ℝ) (hR : ∀ i, 0 < R i)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    M = (1 / 2 : ℂ) • (diagonal (fun i => (R i : ℂ)) * invSylvester R M +
      invSylvester R M * diagonal (fun i => (R i : ℂ))) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul,
    invSylvester, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add]
  have h : (R i : ℂ) + (R j : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos (hR i) (hR j)).ne'
  field_simp

private theorem unitVec_iff_euclidean_norm {d : ℕ} (w : Fin d → ℂ) :
    IsUnitVec w ↔ ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin d))‖ = 1 := by
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
  have hx : ‖x‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := x.norm_sq_eq
  change _ ↔ ‖x‖ = 1
  rw [IsUnitVec, ← hx, sq_eq_one_iff]
  exact ⟨fun h => h.resolve_right (by linarith only [norm_nonneg x]), Or.inl⟩

private theorem expect_eq_inner {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) :
    expect M w = (inner ℂ (WithLp.toLp 2 w) ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M (WithLp.toLp 2 w))).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, WithLp.ofLp_toLp, dotProduct_comm]
  rfl

private theorem sylvester_quad_bound {d : ℕ} (R : Fin d → ℝ) (hR : ∀ i, 0 < R i)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (w : Fin d → ℂ) :
    |expect M w| ≤ ‖invSylvester R M‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin d))‖ *
      ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (diagonal (fun i => (R i : ℂ))) (WithLp.toLp 2 w)‖ := by
  let D := diagonal fun i => (R i : ℂ)
  let S := invSylvester R M
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
  let L := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun i => by simp)
  have hDsym : (L D).toLinearMap.IsSymmetric := by
    rw [coe_toEuclideanCLM_eq_toEuclideanLin]
    exact isSymmetric_toEuclideanLin_iff.mpr hD
  have hSsym : (L S).toLinearMap.IsSymmetric := by
    rw [coe_toEuclideanCLM_eq_toEuclideanLin]
    exact isSymmetric_toEuclideanLin_iff.mpr (invSylvester_isHermitian R hM)
  have hquadratic : expect M w = (inner ℂ (L D x) (L S x)).re := by
    rw [expect_eq_inner]
    change (inner ℂ x (L M x)).re = _
    have hL : L M = (1 / 2 : ℂ) • (L D * L S + L S * L D) := by
      rw [← map_mul, ← map_mul, ← map_add, ← map_smul, ← sylvester_inv R hR M]
    rw [hL]
    simp only [_root_.smul_apply, _root_.add_apply, mul_apply_eq_comp,
      inner_smul_right, inner_add_right]
    have hDx : inner ℂ x (L D (L S x)) = inner ℂ (L D x) (L S x) := (hDsym x (L S x)).symm
    have hSx : inner ℂ x (L S (L D x)) = inner ℂ (L S x) (L D x) := (hSsym x (L D x)).symm
    rw [hDx, hSx, ← inner_conj_symm (L D x) (L S x)]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.conj_re]
    ring
  rw [hquadratic]
  change _ ≤ ‖S‖ * ‖x‖ * ‖L D x‖
  calc
    _ ≤ ‖inner ℂ (L D x) (L S x)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖L D x‖ * ‖L S x‖ := norm_inner_le_norm _ _
    _ ≤ ‖L D x‖ * (‖S‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((L S).le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

private theorem trace_invSylvester {d : ℕ} (R : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℂ)
    (w : Fin d → ℂ) : rtr (invSylvester R (MixedCloning.Optimal.pure w) * M) =
      expect (invSylvester R M) w := by
  have hcomplex : (invSylvester R (MixedCloning.Optimal.pure w) * M).trace =
      star w ⬝ᵥ (invSylvester R M *ᵥ w) := by
    simp only [Matrix.trace, Matrix.diag, mul_apply, dotProduct, mulVec, invSylvester,
      MixedCloning.Optimal.pure, Pi.star_apply, Complex.star_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (R j)]
    ring
  exact congrArg Complex.re hcomplex

private theorem diagonal_relErr_of_invSylvester {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian)
    (hbound : ‖invSylvester (fun i => Real.sqrt (1 + (n : ℝ) / d * a i)) M‖ ≤ 432 * (d : ℝ) / n) :
    ∀ w, IsUnitVec w → |expect M w| ≤
      432 * Real.sqrt ((d / n : ℝ) * (expect (diagonal (fun i => (a i : ℂ))) w + d / n)) := by
  intro w hw
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let R i := Real.sqrt (1 + (n : ℝ) / d * a i)
  let D := diagonal fun i => (R i : ℂ)
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
  let L := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  have hR (i : Fin d) : 0 < R i := Real.sqrt_pos.2 (by have := ha i; positivity)
  have hRsq (i : Fin d) : R i ^ 2 = 1 + (n : ℝ) / d * a i :=
    Real.sq_sqrt (by have := ha i; positivity)
  have hx : ‖x‖ = 1 := (unitVec_iff_euclidean_norm w).mp hw
  have he : expect (diagonal (fun i => (a i : ℂ))) w = ∑ i, a i * ‖w i‖ ^ 2 := by
    unfold expect dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, mul_comm (conj (w i)),
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm : ‖L D x‖ ^ 2 = 1 + (n : ℝ) / d * expect (diagonal (fun i => (a i : ℂ))) w := by
    rw [EuclideanSpace.norm_sq_eq, he]
    simp only [L, D, ofLp_toEuclideanCLM, x, mulVec_diagonal, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, fun i => abs_of_pos (hR i), hRsq, add_mul,
      one_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i, ‖w i‖ ^ 2 = 1 from hw]
  have hrad : (d / n : ℝ) * (expect (diagonal (fun i => (a i : ℂ))) w + d / n) =
      ((d : ℝ) / n * ‖L D x‖) ^ 2 := by
    rw [mul_pow, hnorm]
    field_simp
    ring
  have hfactor : 0 ≤ (d : ℝ) / n * ‖L D x‖ := by positivity
  rw [hrad, Real.sqrt_sq hfactor]
  have h := sylvester_quad_bound R hR hM w
  change _ ≤ ‖invSylvester R M‖ * ‖x‖ * ‖L D x‖ at h
  rw [hx, mul_one] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hbound (norm_nonneg _)).trans_eq (by ring))

open Unitary in
private theorem expect_conjugation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) :
    expect (conjStarAlgAut ℂ _ U M) w = expect M ((↑(star U) : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) := by
  unfold expect
  rw [conjStarAlgAut_apply, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have h : star w ᵥ* (U : Matrix (Fin d) (Fin d) ℂ) =
      star ((↑(star U) : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) := by
    simpa [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star] using
      (star_mulVec (↑(star U) : Matrix (Fin d) (Fin d) ℂ) w).symm
  rw [h, Unitary.coe_star]

open Unitary in
private theorem unitVec_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (w : Fin d → ℂ)
    (hw : IsUnitVec w) : IsUnitVec ((↑U : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) := by
  have hnorm (v : Fin d → ℂ) : expect 1 v = ∑ i, ‖v i‖ ^ 2 := by
    rw [expect_eq_inner, map_one, one_apply_eq_self]
    rw [← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ]
    exact EuclideanSpace.norm_sq_eq _
  unfold IsUnitVec at hw ⊢
  rw [← hnorm]
  have h := expect_conjugation (star U) 1 w
  simp only [map_one, star_star] at h
  rw [← h, hnorm]
  exact hw

private theorem invSylvester_observable {d : ℕ} (R : Fin d → ℝ) (hR : ∀ i, 1 ≤ R i)
    (w : Fin d → ℂ) (hw : IsUnitVec w) :
    let O := invSylvester R (MixedCloning.Optimal.pure w)
    O.IsHermitian ∧ opNorm O ≤ 1 := by
  let O := invSylvester R (MixedCloning.Optimal.pure w)
  have hp : (MixedCloning.Optimal.pure w).IsHermitian := IsHermitian.ext fun i j => by
    simp [MixedCloning.Optimal.pure, mul_comm]
  have hO := invSylvester_isHermitian R hp
  refine ⟨hO, ?_⟩
  let L := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) O
  have hL : L.toLinearMap.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hO
  have hentry (i j : Fin d) : ‖O i j‖ ≤ ‖w i‖ * ‖w j‖ := by
    have hsum : 2 ≤ R i + R j := by linarith only [hR i, hR j]
    have hpos : 0 < R i + R j := by linarith only [hsum]
    have hcoef : 2 / (R i + R j) ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa using hsum)
    simp only [O, invSylvester, MixedCloning.Optimal.pure, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos two_pos hpos), RCLike.norm_conj]
    exact mul_le_of_le_one_left (by positivity) hcoef
  have hquad (x : EuclideanSpace ℂ (Fin d)) : |L.reApplyInnerSelf x| ≤ ‖x‖ ^ 2 := by
    let v := WithLp.ofLp x
    have hv : L.reApplyInnerSelf x = (star v ⬝ᵥ (O *ᵥ v)).re := by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re]
      have h := (expect_eq_inner O v).symm
      rw [show WithLp.toLp 2 v = x from WithLp.toLp_ofLp _ _] at h
      exact h
    rw [hv]
    have e : star v ⬝ᵥ (O *ᵥ v) = ∑ i, ∑ j, conj (v i) * O i j * v j := by
      simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum, mul_assoc]
    have hwv : (∑ i, ‖v i‖ * ‖w i‖) ≤ ‖x‖ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖)
      rw [← x.norm_sq_eq, show ∑ i, ‖w i‖ ^ 2 = 1 from hw, Real.sqrt_one, mul_one,
        Real.sqrt_sq (norm_nonneg _)] at h
      exact h
    calc
      _ ≤ ‖star v ⬝ᵥ (O *ᵥ v)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i, ∑ j, ‖conj (v i) * O i j * v j‖ := by
        rw [e]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, (‖v i‖ * ‖w i‖) * (‖v j‖ * ‖w j‖) := by
        gcongr with i _ j _
        simp only [norm_mul, RCLike.norm_conj]
        calc
          _ ≤ ‖v i‖ * (‖w i‖ * ‖w j‖) * ‖v j‖ := by gcongr; exact hentry i j
          _ = _ := by ring
      _ = (∑ i, ‖v i‖ * ‖w i‖) ^ 2 := by rw [pow_two, Finset.sum_mul_sum]
      _ ≤ _ := by gcongr
  change ‖L‖ ≤ 1
  rw [L.norm_eq_iSup_rayleighQuotient hL]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  simp only [ContinuousLinearMap.rayleighQuotient, abs_div, abs_pow, abs_norm]
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr (by simpa using hquad x)

private theorem invSylvester_variance {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (w : Fin d → ℂ) (hw : IsUnitVec w) :
    let O := invSylvester (fun i => Real.sqrt (1 + (n : ℝ) / d * a i))
      (MixedCloning.Optimal.pure w)
    rtr (O * O) ≤ 1 ∧
      rtr (O * O * diagonal (fun i => (a i : ℂ))) ≤ 4 * (d : ℝ) / n := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let R i := Real.sqrt (1 + (n : ℝ) / d * a i)
  let O := invSylvester R (MixedCloning.Optimal.pure w)
  have hRsq (i : Fin d) : R i ^ 2 = 1 + (n : ℝ) / d * a i :=
    Real.sq_sqrt (by have := ha i; positivity)
  have hR (i : Fin d) : 1 ≤ R i := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ R i := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by have := ha i; positivity))
  have hpos (i j : Fin d) : 0 < R i + R j := by linarith only [hR i, hR j]
  have hO : O.IsHermitian := (invSylvester_observable R hR w hw).1
  have entry (i j : Fin d) : ‖O i j‖ ^ 2 =
      (2 / (R i + R j)) ^ 2 * (‖w i‖ ^ 2 * ‖w j‖ ^ 2) := by
    simp only [O, invSylvester, MixedCloning.Optimal.pure, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos two_pos (hpos i j)), RCLike.norm_conj, mul_pow]
  have diagSq (i : Fin d) : ((O * O) i i).re = ∑ j, ‖O i j‖ ^ 2 := by
    rw [mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hO.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have sumNorm : ∑ i : Fin d, ∑ j : Fin d, ‖w i‖ ^ 2 * ‖w j‖ ^ 2 = 1 := by
    rw [← Finset.sum_mul_sum, show ∑ i, ‖w i‖ ^ 2 = 1 from hw, one_mul]
  constructor
  · change rtr (O * O) ≤ 1
    rw [rtr, Matrix.trace, Complex.re_sum, ← sumNorm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.diag, diagSq]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [entry]
    apply mul_le_of_le_one_left (by positivity)
    have hcoef : 2 / (R i + R j) ≤ 1 := (div_le_iff₀ (hpos i j)).mpr (by linarith only [hR i, hR j])
    simpa using pow_le_pow_left₀ (by positivity : 0 ≤ 2 / (R i + R j)) hcoef 2
  · change rtr (O * O * diagonal (fun i => (a i : ℂ))) ≤ _
    rw [rtr, Matrix.trace, Complex.re_sum]
    calc
      _ = ∑ i, ∑ j, a i * ‖O i j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, diagSq, mul_comm _ (a i), Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, (4 * (d : ℝ) / n) * (‖w i‖ ^ 2 * ‖w j‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [entry, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hden : 0 < (R i + R j) ^ 2 := sq_pos_of_pos (hpos i j)
        rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_div_assoc, div_le_iff₀ hden]
        have hmono : (n : ℝ) / d * a i ≤ (R i + R j) ^ 2 := by
          have H : (R i) ^ 2 ≤ (R i + R j) ^ 2 := by
            apply pow_le_pow_left₀ (by linarith only [hR i]) _ 2
            linarith only [hR j]
          rw [hRsq] at H
          linarith only [H]
        have hmul := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 4 * (d : ℝ) / n by positivity)
        convert hmul using 1
        field_simp
      _ = _ := by
        simp only [← Finset.mul_sum]
        have hunit : ∑ i, ‖w i‖ ^ 2 = 1 := hw
        simp only [hunit, mul_one]

open Unitary in
private theorem rtr_conjugation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) : rtr (conjStarAlgAut ℂ _ U M) = rtr M := by
  unfold rtr
  rw [conjStarAlgAut_apply, trace_mul_cycle (U : Matrix (Fin d) (Fin d) ℂ) M _,
    Unitary.coe_star_mul_self, one_mul]

open Unitary in
private theorem opNorm_conjugation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) : opNorm (conjStarAlgAut ℂ _ U M) = opNorm M := by
  unfold opNorm
  rw [conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]

private theorem rtr_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    rtr (A - B) = rtr A - rtr B := by
  unfold rtr
  rw [Matrix.trace_sub, Complex.sub_re]

private theorem hermitian_conjugation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) :
    (conjStarAlgAut ℂ _ U M).IsHermitian := by
  rw [conjStarAlgAut_apply, ← Unitary.coe_star, Matrix.mul_assoc]
  have h := isHermitian_conjTranspose_mul_mul ((star U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ) hM
  simpa only [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, star_star, Matrix.mul_assoc] using h

private theorem expect_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) :
    expect (A - B) w = expect A w - expect B w := by
  unfold expect
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]

private theorem subGamma_mono_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v v' c : ℝ} (h : IsSubGamma μ X v c) (hv : v ≤ v') :
    IsSubGamma μ X v' c := by
  refine ⟨h.1, h.2.1, fun t ht => ⟨(h.2.2 t ht).1, (h.2.2 t ht).2.trans ?_⟩⟩
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) (by positivity)

private theorem continuous_mixEst {d r : ℕ} (n : ℕ) :
    Continuous (mixEst (d := d) (r := r) n) := by
  refine continuous_matrix fun i j => ?_
  unfold mixEst ptrace2
  refine continuous_finsetSum _ fun z _ => ?_
  simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
  fun_prop

private theorem mixJoint_quadratic_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    (M : Ω → Matrix (Fin d) (Fin d) ℂ) (hM : ∀ p, (M p).IsHermitian)
    (hm : ∀ i j, Measurable (fun p => M p i j))
    (h : ∀ w, IsUnitVec w → IsSubGamma μ (fun p => expect (M p) w)
      (36 * (d : ℝ) / (n : ℝ)^2) (2 / n) ∧ (∫ p, expect (M p) w ∂μ) = 0) :
    ENNReal.ofReal 0.99 ≤ μ {p | opNorm (M p) ≤ 432 * (d : ℝ) / n} := by
  let L := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  let T := fun p => L (M p)
  have hT (p : Ω) : (T p).toLinearMap.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (hM p)
  have he (p : Ω) (x : EuclideanSpace ℂ (Fin d)) :
      (T p).reApplyInnerSelf x = expect (M p) (WithLp.ofLp x) := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re]
    exact (expect_eq_inner (M p) (WithLp.ofLp x)).symm
  refine symmetric_op_concentration d n hd hn T hT ?_ ?_
  · intro x
    simp only [he, expect, dotProduct, mulVec]
    exact Complex.continuous_re.measurable.comp <| Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (Finset.measurable_sum _ fun j _ => (hm i j).mul measurable_const)
  · intro x hx
    let w := WithLp.ofLp x
    have hw : IsUnitVec w := (unitVec_iff_euclidean_norm w).mpr hx
    obtain ⟨hsub, hmean⟩ := h w hw
    simpa only [he, hmean, sub_zero, w] using subgamma_cardinal_tail
      (show (0 : ℝ) < n from Nat.cast_pos.mpr hn) (Nat.cast_nonneg d) hsub

set_option maxHeartbeats 400000 in
theorem relative_error_of_unbiased_subgamma
    (d r n : ℕ) (hd : 0 < d) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ)
    (hmean : ∀ O : Matrix (Fin d) (Fin d) ℂ, O.IsHermitian → opNorm O ≤ 1 →
      (∫ p, rtr (O * mixEst n p.2) ∂mixJoint d r n ψ) = rtr (O * ρ)) :
    ENNReal.ofReal 0.99 ≤ mixJoint d r n ψ {p | RelErr 432 n ρ (mixEst n p.2)} := by
  let μ := mixJoint d r n ψ
  let U := hρ.1.isHermitian.eigenvectorUnitary
  let C := conjStarAlgAut ℂ _ U
  let a : Fin d → ℝ := hρ.1.isHermitian.eigenvalues
  let R i := Real.sqrt (1 + (n : ℝ) / d * a i)
  let A := diagonal fun i => (a i : ℂ)
  let M := fun p : Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ) =>
    invSylvester R (C.symm (mixEst n p.2 - ρ))
  have hρA : C A = ρ := hρ.1.isHermitian.spectral_theorem.symm
  have ha (i : Fin d) : 0 ≤ a i := hρ.1.eigenvalues_nonneg i
  have hR (i : Fin d) : 1 ≤ R i := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by positivity) (ha i)))
  have hMh (p) : (M p).IsHermitian := by
    change (invSylvester R (C.symm (mixEst n p.2 - ρ))).IsHermitian
    apply invSylvester_isHermitian
    change ((conjStarAlgAut ℂ _ U).symm (mixEst n p.2 - ρ)).IsHermitian
    rw [conjStarAlgAut_symm]
    exact hermitian_conjugation (star U) ((mixEst_isHermitian n p.2).sub hρ.1.isHermitian)
  have hMcont : Continuous M := by
    have hc : Continuous (fun p : Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ) =>
        C.symm (mixEst n p.2 - ρ)) := by
      dsimp only [C]
      simp_rw [conjStarAlgAut_symm_apply]
      exact (continuous_const.matrix_mul ((continuous_mixEst n).comp continuous_snd |>.sub
        continuous_const)).matrix_mul continuous_const
    unfold M invSylvester
    exact continuous_matrix fun i j => continuous_const.mul (hc.matrix_elem i j)
  have hobs (w : Fin d → ℂ) (hw : IsUnitVec w) :
      IsSubGamma μ (fun p => expect (M p) w) (36 * (d : ℝ) / (n : ℝ)^2) (2 / n) ∧
        (∫ p, expect (M p) w ∂μ) = 0 := by
    let O := invSylvester R (MixedCloning.Optimal.pure w)
    obtain ⟨hOh, hOn⟩ := invSylvester_observable R hR w hw
    have hCOh : (C O).IsHermitian := hermitian_conjugation U hOh
    have hCOn : opNorm (C O) ≤ 1 := (opNorm_conjugation U O).trans_le hOn
    let X := fun p : Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ) =>
      rtr (C O * mixEst n p.2)
    let m := rtr (C O * ρ)
    let v := 2 * ((2 * r * rtr (C O * C O) + 4 * n * rtr (C O * C O * ρ)) / (n : ℝ) ^ 2)
    have hX : IsSubGamma μ X v (2 / n) := by
      simpa [X, μ, v, div_eq_mul_inv] using (proposition_4_7 d r n hn hrd ρ hρ ψ hψ (C O) hCOn).2 hCOh
    have := hX.1
    have hm : (∫ p, X p ∂μ) = m := hmean (C O) hCOh hCOn
    have hX' (p) : expect (M p) w = X p - m := by
      change expect (invSylvester R (C.symm (mixEst n p.2 - ρ))) w = _
      rw [← trace_invSylvester]
      change rtr (O * C.symm (mixEst n p.2 - ρ)) = _
      rw [← rtr_conjugation U (O * C.symm (mixEst n p.2 - ρ))]
      change rtr (C (O * C.symm (mixEst n p.2 - ρ))) = _
      rw [map_mul, StarAlgEquiv.apply_symm_apply, mul_sub, rtr_sub]
    have he : (∫ p, expect (M p) w ∂μ) = 0 := by
      simp_rw [hX']
      rw [integral_sub hX.2.1 (integrable_const m), integral_const, probReal_univ, one_smul, hm, sub_self]
    have hY : IsSubGamma μ (fun p => expect (M p) w) v (2 / n) := by
      refine ⟨hX.1, ?_, fun t ht => ?_⟩
      · simp_rw [hX']
        exact hX.2.1.sub (integrable_const m)
      · rw [he]
        simpa only [hX', sub_zero, hm] using hX.2.2 t ht
    obtain ⟨hTr, hTrA⟩ := invSylvester_variance hd hn a ha w hw
    have hboundTrace : rtr (C O * C O) ≤ 1 := by
      rw [← map_mul]
      exact (rtr_conjugation U _).trans_le hTr
    have hboundTraceRho : rtr (C O * C O * ρ) ≤ 4 * (d : ℝ) / n := by
      rw [← hρA, ← map_mul, ← map_mul]
      exact (rtr_conjugation U _).trans_le hTrA
    have hv : v ≤ 36 * (d : ℝ) / (n : ℝ)^2 := by
      have hrd' : (r : ℝ) ≤ d := by exact_mod_cast hrd
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hh₁ : 2 * (r : ℝ) * rtr (C O * C O) ≤ 2 * (d : ℝ) := by
        exact (mul_le_mul_of_nonneg_left hboundTrace (by positivity)).trans
          (by simpa using mul_le_mul_of_nonneg_left hrd' (show 0 ≤ (2 : ℝ) by norm_num))
      have hh₂ : 4 * (n : ℝ) * rtr (C O * C O * ρ) ≤ 16 * (d : ℝ) := by
        refine (mul_le_mul_of_nonneg_left hboundTraceRho (by positivity)).trans_eq ?_
        field_simp
        ring
      change 2 * ((_ + _) / (n : ℝ) ^ 2) ≤ _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [hh₁, hh₂]
    exact ⟨subGamma_mono_variance hY hv, he⟩
  have hprob : IsProbabilityMeasure μ := by
    obtain ⟨i⟩ := (Fin.pos_iff_nonempty.mp hd)
    have hi : IsUnitVec (Pi.single i 1 : Fin d → ℂ) := by
      unfold IsUnitVec
      rw [Finset.sum_eq_single i] <;> simp +contextual
    exact (hobs _ hi).1.1
  have hconc := mixJoint_quadratic_concentration d n hd hn M hMh
    (fun i j => (hMcont.matrix_elem i j).measurable) hobs
  refine hconc.trans (measure_mono fun p hp => ?_)
  change RelErr 432 n ρ (mixEst n p.2)
  intro w hw
  let z := ((↑(star U) : Matrix (Fin d) (Fin d) ℂ)) *ᵥ w
  have hz : IsUnitVec z := unitVec_unitary (star U) w hw
  have hs : (C.symm (mixEst n p.2 - ρ)).IsHermitian := by
    change ((conjStarAlgAut ℂ _ U).symm (mixEst n p.2 - ρ)).IsHermitian
    rw [conjStarAlgAut_symm]
    exact hermitian_conjugation (star U) ((mixEst_isHermitian n p.2).sub hρ.1.isHermitian)
  have hp' : ‖invSylvester R (C.symm (mixEst n p.2 - ρ))‖ ≤ 432 * (d : ℝ) / n := hp
  have h := diagonal_relErr_of_invSylvester hd hn a ha _ hs hp' z hz
  have h₁ : expect (mixEst n p.2 - ρ) w = expect (C.symm (mixEst n p.2 - ρ)) z := by
    simpa only [C, StarAlgEquiv.apply_symm_apply] using expect_conjugation U
      (C.symm (mixEst n p.2 - ρ)) w
  have h₂ : expect ρ w = expect A z := hρA ▸ expect_conjugation U A w
  rw [h₁, h₂]
  exact h


private theorem overlap_pow_expand {a : Type} [Fintype a] (n : ℕ) (u v : a → ℂ) :
    (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i : Fin n → a, ∑ j : Fin n → a,
        (∏ t, u (j t) * conj (u (i t))) * tensorPower n (MixedCloning.Optimal.pure v) i j := by
  have hnorm : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ((star v ⬝ᵥ u) * conj (star v ⬝ᵥ u)) ^ n := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
  rw [hnorm, mul_pow]
  have T (f : a → ℂ) : (∑ x, f x) ^ n = ∑ i : Fin n → a, ∏ t, f (i t) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin n) x => f x))
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
  rw [T, T, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  change _ = (∏ t, u (j t) * conj (u (i t))) * ∏ t, v (i t) * conj (v (j t))
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

private theorem column_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) = 1 := by
  classical
  have hu' : ∑ x, u x * conj (u x) = 1 := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have H (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) * permMatrix n π i j) =
        ∏ t, u (i t) * conj (u (i t)) := by
    rw [Finset.sum_eq_single (i ∘ π)]
    · have hπ : i = (i ∘ π) ∘ π.symm := by ext t; simp
      unfold permMatrix
      rw [if_pos hπ, mul_one]
      simp only [Function.comp_apply, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp π (fun t => u (i t))]
    · intro j _ hj
      have h : i ≠ j ∘ π.symm := fun h => hj (by rw [h]; ext t; simp)
      simp [permMatrix, h]
    · simp
  simp_rw [H]
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => u x * conj (u x)), hu', Finset.prod_const_one]

private theorem slot_perm_sum {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (x y : a) (π : Equiv.Perm (Fin (n+1))) :
    (∑ i : Fin n → a, ∑ j : Fin n → a,
      (∏ t, u (j t) * conj (u (i t))) * permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)) =
    if π 0 = 0 then (if x = y then 1 else 0) else u x * conj (u y) := by
  classical
  let normalize (v : a) : ℂ := u v * conj (u v)
  have hnorm : ∑ v, normalize v = 1 := by
    simp_rw [normalize, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hu
  have hm (i : Fin n → a) :
      (∑ j : Fin n → a, (∏ t, u (j t) * conj (u (i t))) *
        permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)) =
      if y = Fin.cons (α := fun _ => a) x i (π 0) then
        ∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) * conj (u (i t)) else 0 := by
    let j₀ (t : Fin n) := Fin.cons (α := fun _ => a) x i (π t.succ)
    have huv (j : Fin n → a) : Fin.cons (α := fun _ => a) x i = Fin.cons (α := fun _ => a) y j ∘ π.symm ↔
        y = Fin.cons (α := fun _ => a) x i (π 0) ∧ j = j₀ := by
      constructor
      · intro h
        constructor
        · have hh := congrFun h (π 0)
          simpa using hh.symm
        · ext t
          have hh := congrFun h (π t.succ)
          simpa [j₀] using hh.symm
      · intro ⟨hy, hj⟩
        ext t
        have ht : t = π (π.symm t) := (π.apply_symm_apply t).symm
        conv_lhs => rw [ht]
        simp only [Function.comp_apply]
        refine Fin.cases ?_ (fun k => ?_) (π.symm t)
        · simpa using hy.symm
        · rw [Fin.cons_succ, hj]
    rw [Finset.sum_eq_single j₀]
    · unfold permMatrix
      by_cases h : y = Fin.cons (α := fun _ => a) x i (π 0)
      · rw [if_pos ((huv j₀).mpr ⟨h, rfl⟩), if_pos h, mul_one]
      · rw [if_neg (fun H => h ((huv j₀).mp H).1), if_neg h, mul_zero]
    · intro j _ hj
      simp [permMatrix, huv, hj]
    · simp
  simp_rw [hm]
  let p := (Equiv.Perm.decomposeFin π).1
  let e := (Equiv.Perm.decomposeFin π).2
  have hπ : Equiv.Perm.decomposeFin.symm (p, e) = π := Equiv.symm_apply_apply _ _
  have hp₀ : π 0 = p := by rw [← hπ, Equiv.Perm.decomposeFin_symm_apply_zero]
  have hpS (t : Fin n) : π t.succ = Equiv.swap 0 p (e t).succ := by rw [← hπ, Equiv.Perm.decomposeFin_symm_apply_succ]
  have hpFormula : ∀ t : Fin n, π t.succ = Equiv.swap 0 p (e t).succ := hpS
  rw [hp₀]
  revert hpFormula
  refine Fin.cases ?_ (fun k => ?_) p
  · intro hperm
    by_cases hxy : x = y
    · subst y
      have he (i : Fin n → a) : (∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) * conj (u (i t))) =
          ∏ t, normalize (i t) := by
        have hv : ∏ t : Fin n, u (Fin.cons (α := fun _ => a) x i (π t.succ)) = ∏ t, u (i t) := by
          simp only [hperm, Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
          exact Equiv.prod_comp e (fun t => u (i t))
        simp only [Finset.prod_mul_distrib, normalize, hv]
      simp only [Fin.cons_zero, ↓reduceIte, he]
      rw [← Fintype.prod_sum, hnorm, Finset.prod_const_one]
    · simp [hxy, Ne.symm hxy]
  · intro hperm
    simp only [Fin.succ_ne_zero, if_false, Fin.cons_succ]
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      have hprod (i : Fin (m+1) → a) (hy : y = i k) :
          (∏ t : Fin (m+1), u ((Fin.cons (α := fun _ => a) x i) (π t.succ)) * conj (u (i t))) =
            u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) := by
        simp only [hperm, Finset.prod_mul_distrib]
        rw [Equiv.prod_comp e (fun t => u (Fin.cons (α := fun _ => a) x i (Equiv.swap 0 k.succ t.succ)))]
        have hg (t : Fin (m+1)) : Fin.cons (α := fun _ => a) x i (Equiv.swap 0 k.succ t.succ) = (Function.update i k x) t := by
          by_cases ht : t = k
          · subst t
            simp [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using ht), Fin.cons_succ,
              Function.update_of_ne ht]
        simp_rw [hg]
        rw [Fin.prod_univ_succAbove (fun t => u (Function.update i k x t)) k,
          Fin.prod_univ_succAbove (fun t => conj (u (i t))) k, Function.update_self, ← hy]
        simp only [Function.update_of_ne (Fin.succAbove_ne _ _), normalize, Finset.prod_mul_distrib]
        ring
      have hreplace (i : Fin (m+1) → a) :
          (if y = i k then ∏ t : Fin (m+1), u ((Fin.cons (α := fun _ => a) x i) (π t.succ)) * conj (u (i t)) else 0) =
            if y = i k then u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) else 0 := by
        split_ifs with hi
        · exact hprod i hi
        · rfl
      simp_rw [hreplace]
      let E := Fin.insertNthEquiv (fun _ : Fin (m+1) => a) k
      rw [← Equiv.sum_comp E (fun i => if y = i k then
        u x * conj (u y) * ∏ t, normalize (i (k.succAbove t)) else 0)]
      simp only [E, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, ← Finset.mul_sum, ← Fintype.prod_sum, hnorm, Finset.prod_const_one, mul_one]
      · intro v _ hv
        simp [Ne.symm hv]
      · simp





private theorem perm_weight_sum (n : ℕ) (a b : ℂ) :
    (∑ π : Equiv.Perm (Fin (n+1)), if π 0 = 0 then a else b) =
      (n.factorial : ℂ) * (a + (n : ℂ) * b) := by
  classical
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm (fun π => if π 0 = 0 then a else b)]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem weight_normalizer {d n : ℕ} (hd : 0 < d) :
    (symDimension d n : ℂ) * (1 / (∏ j : Fin n, (d + (j : ℕ) : ℂ))) * n.factorial = 1 := by
  have hprod : (∏ j : Fin n, (d + (j : ℕ) : ℂ)) = ↑(d.ascFactorial n) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    push_cast
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ => (d : ℂ) + (j : ℂ)) n
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul]
  simp only [symDimension, Nat.add_comm n d]
  have hchoose : 0 < (d + n - 1).choose n := Nat.choose_pos (by omega)
  have hcn : ((d + n - 1).choose n : ℂ) ≠ 0 := by exact_mod_cast hchoose.ne'
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp





private theorem moment_overlap_next {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u) (x y : a)
    (hint : ∀ i j : Fin (n+1) → a,
      Integrable (fun v => tensorPower (n+1) (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin (n+1) → a,
      (∫ v, tensorPower (n+1) (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix (n+1) π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) * MixedCloning.Optimal.pure v x y ∂μ) =
      (1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial *
        ((if x = y then 1 else 0) + (n : ℂ) * MixedCloning.Optimal.pure u x y) := by
  classical
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  let J (v : a → ℂ) (i j : Fin n → a) := tensorPower (n+1) (MixedCloning.Optimal.pure v)
    (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) * MixedCloning.Optimal.pure v x y =
      ∑ i, ∑ j, f i j * J v i j := by
    rw [overlap_pow_expand n u v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [J, f, tensorPower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hi (i j : Fin n → a) : Integrable (fun v => f i j * J v i j) μ :=
    (hint _ _).const_mul _
  let c := 1 / (∏ k : Fin (n+1), (Fintype.card a + (k : ℕ) : ℂ))
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, J, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i)
    (Fin.cons (α := fun _ => a) y j))) = _
  let P (π : Equiv.Perm (Fin (n+1))) (i j : Fin n → a) :=
    permMatrix (n+1) π (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j)
  change (∑ i, ∑ j, f i j * (c * ∑ π, P π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, P π i j) = c * ∑ π, f i j * P π i j := by
    rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * P π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * P π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * P π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin (n+1))) :
          (∑ i, ∑ j, f i j * P π i j) = if π 0 = 0 then (if x = y then 1 else 0) else u x * conj (u y) :=
        slot_perm_sum n u hu x y π
      simp_rw [hsumπ, perm_weight_sum n, MixedCloning.Optimal.pure]
      ring





private theorem moment_overlap {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (u : a → ℂ) (hu : IsUnitVec u)
    (hint : ∀ i j : Fin n → a,
      Integrable (fun v => tensorPower n (MixedCloning.Optimal.pure v) i j) μ)
    (hM : ∀ i j : Fin n → a,
      (∫ v, tensorPower n (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix n π i j) :
    (∫ v, (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) ∂μ) =
      (1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))) * n.factorial := by
  classical
  let c := 1 / (∏ k : Fin n, (Fintype.card a + (k : ℕ) : ℂ))
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have h (v : a → ℂ) : (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ) =
      ∑ i, ∑ j, f i j * tensorPower n (MixedCloning.Optimal.pure v) i j := overlap_pow_expand n u v
  have hi (i j : Fin n → a) : Integrable
      (fun v => f i j * tensorPower n (MixedCloning.Optimal.pure v) i j) μ := (hint _ _).const_mul _
  simp_rw [h, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, hM]
  change (∑ i, ∑ j, f i j * (c * ∑ π, permMatrix n π i j)) = _
  have hsum (i j : Fin n → a) : f i j * (c * ∑ π, permMatrix n π i j) =
      c * ∑ π, f i j * permMatrix n π i j := by rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ = c * ∑ i, ∑ j, ∑ π, f i j * permMatrix n π i j := by
      simp_rw [hsum]
      simp only [Finset.mul_sum]
    _ = c * ∑ π, ∑ i, ∑ j, f i j * permMatrix n π i j := by
      congr 1
      trans ∑ i, ∑ π, ∑ j, f i j * permMatrix n π i j
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      have hsumπ (π : Equiv.Perm (Fin n)) : (∑ i, ∑ j, f i j * permMatrix n π i j) = 1 :=
        column_perm_sum n u hu π
      simp only [hsumπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, c]

private theorem weighted_gps_mean {a : Type} [Fintype a] [DecidableEq a] {μ : Measure (a → ℂ)}
    (n : ℕ) (hn : 0 < n) (hd : 0 < Fintype.card a) (u : a → ℂ) (hu : IsUnitVec u) (x y : a)
    (hHint : ∀ m (i j : Fin m → a), Integrable
      (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) μ)
    (hHM : ∀ m (i j : Fin m → a),
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂μ) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j) :
    ∫ v, (hayashiWeight n u v : ℂ) * gpsEst n v x y ∂μ = MixedCloning.Optimal.pure u x y := by
  let D := Fintype.card a
  let W := fun v : a → ℂ => (↑(‖star v ⬝ᵥ u‖ ^ (2 * n)) : ℂ)
  let P := fun v : a → ℂ => MixedCloning.Optimal.pure v x y
  let I := (1 : Matrix a a ℂ) x y
  let f (i j : Fin n → a) := ∏ t, u (j t) * conj (u (i t))
  have hW : Integrable W μ := by
    simp_rw [W, overlap_pow_expand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hHint _ i j).const_mul (f i j)
  have hWP : Integrable (fun v => W v * P v) μ := by
    have he (v : a → ℂ) : W v * P v = ∑ i, ∑ j, f i j * tensorPower (n+1)
        (MixedCloning.Optimal.pure v) (Fin.cons (α := fun _ => a) x i) (Fin.cons (α := fun _ => a) y j) := by
      dsimp only [W]
      rw [overlap_pow_expand, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, tensorPower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, P]
      ring
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hHint _ _ _).const_mul _
  have he (v : a → ℂ) : (hayashiWeight n u v : ℂ) * gpsEst n v x y =
      ((symDimension D n : ℂ) * ((D + n : ℂ) / n)) * (W v * P v) -
        ((symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I)) * W v := by
    simp only [hayashiWeight, gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast, P, W, D, I]
    ring
  simp_rw [he]
  rw [integral_sub (hWP.const_mul _) (hW.const_mul _), integral_const_mul, integral_const_mul]
  have H1 := moment_overlap n u hu (hHint n) (hHM n)
  have H2 := moment_overlap_next n u hu x y (hHint (n+1)) (hHM (n+1))
  change (∫ v, W v ∂μ) = _ at H1
  change (∫ v, W v * P v ∂μ) = _ at H2
  rw [H1, H2]
  have hprod : (∏ j : Fin (n+1), (D + (j : ℕ) : ℂ)) =
      (∏ j : Fin n, (D + (j : ℕ) : ℂ)) * (D + n : ℂ) := by
    rw [Fin.prod_univ_castSucc]
    simp
  change _ = MixedCloning.Optimal.pure u x y
  rw [show (if x = y then (1 : ℂ) else 0) = I from Matrix.one_apply.symm, hprod]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hDn : (D + n : ℂ) ≠ 0 := by exact_mod_cast (show D + n ≠ 0 by omega)
  have hP : (∏ j : Fin n, (D + (j : ℕ) : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (show D + j.val ≠ 0 by omega)
  have hnormal := weight_normalizer (n := n) hd
  change (symDimension D n : ℂ) * (1 / (∏ j : Fin n, (D + (j : ℕ) : ℂ))) * n.factorial = 1 at hnormal
  let K : ℂ := ∏ j : Fin n, (D + (j : ℕ) : ℂ)
  change (symDimension D n : ℂ) * (1 / K) * n.factorial = 1 at hnormal
  change (symDimension D n : ℂ) * ((D + n : ℂ) / n) *
      (1 / (K * (D + n : ℂ)) * n.factorial * (I + (n : ℂ) * MixedCloning.Optimal.pure u x y)) -
      ((symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I)) * (1 / K * n.factorial) = _
  have hfactor : ∀ J : ℂ,
      (symDimension D n : ℂ) * ((D + n : ℂ) / n) * (1 / (K * (D + n : ℂ)) * n.factorial * J) =
      ((symDimension D n : ℂ) * (1 / K) * n.factorial) * (J / n) := by
    intro J
    have : K ≠ 0 := hP
    field_simp
  rw [hfactor, hnormal, one_mul, show (symDimension D n : ℂ) * ((n : ℂ)⁻¹ * I) * (1 / K * n.factorial) =
    ((symDimension D n : ℂ) * (1 / K) * n.factorial) * (I / n) by ring, hnormal, one_mul]
  field_simp
  ring

private theorem purification_dims {d r : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    {ψ : Fin d × Fin r → ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) (hψ : IsPurification ρ ψ) :
    0 < d ∧ 0 < r := by
  constructor
  · by_contra! hd
    have : d = 0 := by omega
    subst d
    simpa [Matrix.trace] using hρ.2
  · by_contra! hr
    have : r = 0 := by omega
    subst r
    have hzero : ρ = 0 := by
      rw [← hψ]
      ext i j
      simp [ptrace2]
    have htrace := hρ.2
    rw [hzero, Matrix.trace_zero] at htrace
    exact zero_ne_one htrace

private theorem ptrace2_rotPurif {d r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    (ψ : Fin d × Fin r → ℂ) :
    ptrace2 (MixedCloning.Optimal.pure (rotPurif U ψ)) =
      ptrace2 (MixedCloning.Optimal.pure ψ) := by
  let V : Matrix (Fin r) (Fin r) ℂ := U
  have hU : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  ext i j
  change (∑ z, (∑ k, V z k * ψ (i,k)) * conj (∑ l, V z l * ψ (j,l))) =
    ∑ k, ψ (i,k) * conj (ψ (j,k))
  have hentry (l k : Fin r) : (∑ z, conj (V z l) * V z k) = (1 : Matrix (Fin r) (Fin r) ℂ) l k := by
    change (Vᴴ * V) l k = _
    rw [hU]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ l, ∑ k, (∑ z, conj (V z l) * V z k) * (ψ (i,k) * conj (ψ (j,l))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ k, ∑ l, (∑ z, conj (V z l) * V z k) * (ψ (i,k) * conj (ψ (j,l))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [hentry, Matrix.one_apply_eq, one_mul]
      · intro l _ hlk
        rw [hentry, Matrix.one_apply_ne hlk, zero_mul]
      · simp

private theorem purification_unit {d r : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    {ψ : Fin d × Fin r → ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) (hψ : IsPurification ρ ψ) :
    IsUnitVec ψ := by
  have h := congrArg Complex.re hρ.2
  rw [← hψ] at h
  change (∑ i : Fin d, ∑ z : Fin r, ψ (i,z) * conj (ψ (i,z))).re = _ at h
  simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.one_re] at h
  rw [IsUnitVec, Fintype.sum_prod_type]
  exact h





private def firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a)
    (U : Matrix.unitaryGroup (Fin (Fintype.card a)) ℂ) : a → ℂ :=
  fun x => (U : Matrix (Fin (Fintype.card a)) (Fin (Fintype.card a)) ℂ) (Fintype.equivFin a x) ⟨0, h⟩

private theorem continuous_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    Continuous (firstColumn h) :=
  continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _

private theorem unifPure_eq_map_firstColumn {a : Type} [Fintype a] (h : 0 < Fintype.card a) :
    unifPure a = (haar (Fintype.card a)).map (firstColumn h) := by
  rw [unifPure, dif_pos h]
  congr 1
  funext U x
  simp [firstColumn, Matrix.col]

private theorem continuous_hayashiWeight {X a : Type} [TopologicalSpace X] [Fintype a]
    (n : ℕ) {u v : X → a → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => hayashiWeight n (u x) (v x)) := by
  unfold hayashiWeight
  exact continuous_const.mul ((hv.star.dotProduct hu).norm.pow _)

private theorem continuous_rotPurif {d r : ℕ} (ψ : Fin d × Fin r → ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ => rotPurif U ψ) := by
  apply continuous_pi
  intro i
  unfold rotPurif
  exact continuous_finsetSum _ fun j _ => (continuous_subtype_val.matrix_elem _ _).mul continuous_const

private theorem continuous_gpsEst_entry {a : Type} [Fintype a] [DecidableEq a]
    (n : ℕ) (x y : a) : Continuous (fun v : a → ℂ => gpsEst n v x y) := by
  simp only [gpsEst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
  fun_prop

private theorem continuous_mixEst_entry {d r : ℕ} (n : ℕ) (x y : Fin d) :
    Continuous (fun v : Fin d × Fin r → ℂ => mixEst n v x y) := by
  change Continuous (fun v : Fin d × Fin r → ℂ => ∑ z : Fin r, gpsEst n v (x,z) (y,z))
  exact continuous_finsetSum _ fun z _ => continuous_gpsEst_entry n (x,z) (y,z)

private theorem weighted_gps_integrable {a : Type} [Fintype a] [DecidableEq a]
    (h : 0 < Fintype.card a) (n : ℕ) (u : a → ℂ) (x y : a) :
    Integrable (fun v => (hayashiWeight n u v : ℂ) * gpsEst n v x y) (unifPure a) := by
  rw [unifPure_eq_map_firstColumn h]
  have hc := (Complex.continuous_ofReal.comp (continuous_hayashiWeight n (u := fun _ : a → ℂ => u) continuous_const continuous_id)).mul
    (continuous_gpsEst_entry n x y)
  apply (integrable_map_measure hc.aestronglyMeasurable (continuous_firstColumn h).measurable.aemeasurable).mpr
  exact (hc.comp (continuous_firstColumn h)).integrable_of_hasCompactSupport isClosed_closure.isCompact

private theorem mixJoint_mean_entry_of_weighted_gps {d r : ℕ} (n : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ)
    (hGPS : ∀ u : Fin d × Fin r → ℂ, IsUnitVec u → ∀ x y,
      (∫ v, (hayashiWeight n u v : ℂ) * gpsEst n v x y ∂unifPure (Fin d × Fin r)) =
        MixedCloning.Optimal.pure u x y) (i j : Fin d) :
    (∫ p, mixEst n p.2 i j ∂mixJoint d r n ψ) = ρ i j := by
  let a := Fin d × Fin r
  let μ := haar r
  let ν := unifPure a
  let c : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) → ℝ :=
    fun p => hayashiWeight n (rotPurif p.1 ψ) p.2
  let F := fun p : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) => mixEst n p.2 i j
  have hdim : 0 < Fintype.card a := by
    obtain ⟨hd, hr⟩ := purification_dims hρ hψ
    simp only [a, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hd hr
  have hc : Continuous c := continuous_hayashiWeight n ((continuous_rotPurif ψ).comp continuous_fst) continuous_snd
  have hF : Continuous F := (continuous_mixEst_entry (r := r) n i j).comp continuous_snd
  have hF' : Continuous (fun p => (c p : ℂ) * F p) :=
    (Complex.continuous_ofReal.comp hc).mul hF
  have hInt : Integrable (fun p => (c p : ℂ) * F p) (μ.prod ν) := by
    have hprod : μ.prod ν = ((haar r).prod (haar (Fintype.card a))).map
        (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (continuous_firstColumn hdim).measurable,
        Measure.map_id, ← unifPure_eq_map_firstColumn hdim]
    rw [hprod]
    have hmap : Continuous (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
      continuous_id.prodMap (continuous_firstColumn hdim)
    have hm : Measurable (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
      measurable_id.prodMap (continuous_firstColumn hdim).measurable
    apply (integrable_map_measure hF'.aestronglyMeasurable hm.aemeasurable).mpr
    have hcont := (hF'.comp hmap).norm
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
    exact (integrable_const B).mono' (hF'.measurable.comp hm).aestronglyMeasurable <|
      Filter.Eventually.of_forall fun x => hB ⟨x, Set.mem_univ _, rfl⟩
  change (∫ p, F p ∂(μ.prod ν).withDensity fun p => ENNReal.ofReal (c p)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcpos (p) : 0 ≤ c p := by unfold c hayashiWeight; positivity
  simp_rw [ENNReal.toReal_ofReal (hcpos _), Complex.real_smul]
  rw [integral_prod _ hInt]
  have hinner (U : Matrix.unitaryGroup (Fin r) ℂ) :
      (∫ v, (c (U,v) : ℂ) * F (U,v) ∂ν) = ρ i j := by
    let u := rotPurif U ψ
    have huρ : IsPurification ρ u := (ptrace2_rotPurif U ψ).trans hψ
    have hu := purification_unit hρ huρ
    change (∫ v, (hayashiWeight n u v : ℂ) * (∑ z : Fin r, gpsEst n v (i,z) (j,z)) ∂ν) = _
    simp only [Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun z _ => weighted_gps_integrable hdim n u (i,z) (j,z))]
    calc
      _ = ∑ z : Fin r, MixedCloning.Optimal.pure u (i,z) (j,z) :=
        Finset.sum_congr rfl fun z _ => hGPS u hu (i,z) (j,z)
      _ = ρ i j := congrFun (congrFun huρ i) j
  simp_rw [hinner, integral_const, probReal_univ, one_smul]





private theorem mixJoint_weighted_integrable {d r : ℕ} (n : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ) (i j : Fin d) :
    Integrable (fun p => mixEst n p.2 i j) (mixJoint d r n ψ) := by
  let a := Fin d × Fin r
  let c : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) → ℝ :=
    fun p => hayashiWeight n (rotPurif p.1 ψ) p.2
  let μ := haar r
  let ν := unifPure a
  let F : Matrix.unitaryGroup (Fin r) ℂ × (a → ℂ) → ℂ := fun p => mixEst n p.2 i j
  have hdim : 0 < Fintype.card a := by
    obtain ⟨hd, hr⟩ := purification_dims hρ hψ
    simp only [a, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hd hr
  have hc : Continuous c := continuous_hayashiWeight n ((continuous_rotPurif ψ).comp continuous_fst) continuous_snd
  have hF : Continuous F := (continuous_mixEst_entry n i j).comp continuous_snd
  have hcpos (p) : 0 ≤ c p := by unfold c hayashiWeight; positivity
  change Integrable F ((μ.prod ν).withDensity fun p => ENNReal.ofReal (c p))
  have hc' : Measurable (fun p => ENNReal.ofReal (c p)) := hc.measurable.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul₀' hc'.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hcpos _), Complex.real_smul]
  have hF' : Continuous (fun p => (c p : ℂ) * F p) := (Complex.continuous_ofReal.comp hc).mul hF
  have hprod : μ.prod ν = ((haar r).prod (haar (Fintype.card a))).map
      (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (continuous_firstColumn hdim).measurable,
      Measure.map_id, ← unifPure_eq_map_firstColumn hdim]
  rw [hprod]
  have hmap : Continuous (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
    continuous_id.prodMap (continuous_firstColumn hdim)
  have hm : Measurable (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _) (firstColumn hdim)) :=
    measurable_id.prodMap (continuous_firstColumn hdim).measurable
  apply (integrable_map_measure hF'.aestronglyMeasurable hm.aemeasurable).mpr
  have hcont := (hF'.comp hmap).norm
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
  exact (integrable_const B).mono' (hF'.measurable.comp hm).aestronglyMeasurable <|
    Filter.Eventually.of_forall fun x => hB ⟨x, Set.mem_univ _, rfl⟩

private theorem mixJoint_rtr_mean_of_weighted_gps {d r : ℕ} (n : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ)
    (hGPS : ∀ u : Fin d × Fin r → ℂ, IsUnitVec u → ∀ x y,
      (∫ v, (hayashiWeight n u v : ℂ) * gpsEst n v x y ∂unifPure (Fin d × Fin r)) =
        MixedCloning.Optimal.pure u x y) (O : Matrix (Fin d) (Fin d) ℂ) :
    (∫ p, rtr (O * mixEst n p.2) ∂mixJoint d r n ψ) = rtr (O * ρ) := by
  let μ := mixJoint d r n ψ
  let J : Fin d → Fin d → Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ) → ℂ :=
    fun i j p => O i j * mixEst n p.2 j i
  have hInt (i j : Fin d) : Integrable (J i j) μ :=
    (mixJoint_weighted_integrable n ρ hρ ψ hψ j i).const_mul _
  have hTr (p : Matrix.unitaryGroup (Fin r) ℂ × (Fin d × Fin r → ℂ)) :
      (O * mixEst n p.2).trace = ∑ i, ∑ j, J i j p := rfl
  unfold rtr
  simp_rw [hTr]
  change (∫ p, RCLike.re (∑ i, ∑ j, J i j p) ∂μ) = _
  rw [integral_re (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
  apply congrArg Complex.re
  change (∑ i : Fin d, ∫ p, ∑ j : Fin d, J i j p ∂μ) = ∑ i : Fin d, ∑ j : Fin d, O i j * ρ j i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hInt i j)]
  exact Finset.sum_congr rfl fun j _ => by
    change (∫ p, O i j * mixEst n p.2 j i ∂μ) = O i j * ρ j i
    rw [integral_const_mul, mixJoint_mean_entry_of_weighted_gps n ρ hρ ψ hψ hGPS]

private theorem unitary_measure_eq (d : ℕ) :
    MixedCloning.Optimal.unitaryMeasurable d = (Subtype.instMeasurableSpace :
      MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)) := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
  have hB : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.borelSpace _
  exact hB.measurable_eq.symm

private theorem cast_probability {G : Type} {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hp : @IsProbabilityMeasure G s μ) :
    @IsProbabilityMeasure G t (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hp

private theorem cast_invariant {G : Type} [Mul G] {s t : MeasurableSpace G} (h : s = t)
    (μ : @Measure G s) (hi : @Measure.IsMulLeftInvariant G s _ μ) :
    @Measure.IsMulLeftInvariant G t _ (cast (congrArg (fun m => @Measure G m) h) μ) := by
  subst t
  exact hi

private theorem map_cast_measure {G H : Type} [MeasurableSpace H] {s t : MeasurableSpace G}
    (h : s = t) (μ : @Measure G s) (g : G → H) :
    @Measure.map G H t _ g (cast (congrArg (fun m => @Measure G m) h) μ) =
      @Measure.map G H s _ g μ := by
  subst t
  rfl

private def normalizedHaarBasis (d : ℕ) : IncoherentPurity.Adaptive.HaarBasis d where
  law := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
    (unitary_measure_eq d)) (haar d)
  probability := cast_probability (unitary_measure_eq d) (haar d) (haarProbability d)
  invariant U := by
    have h : Measure.IsMulLeftInvariant (haar d) := by unfold haar; infer_instance
    let μ' := cast (congrArg (fun m => @Measure (Matrix.unitaryGroup (Fin d) ℂ) m)
      (unitary_measure_eq d)) (haar d)
    let : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := Subtype.instMeasurableSpace
    have : Measure.IsMulLeftInvariant μ' := cast_invariant (unitary_measure_eq d) (haar d) h
    exact map_mul_left_eq_self μ' U

private theorem transportHaarMoments
    (hHaar : ∀ {d : ℕ} (hd : 0 < d) (H : IncoherentPurity.Adaptive.HaarBasis d) (r : ℕ),
      (∀ i j, Integrable (fun v => IncoherentPurity.Adaptive.tensorPower
        (IncoherentPurity.Adaptive.outer v) r i j) (IncoherentPurity.Adaptive.pureHaar H)) ∧
      (Matrix.of fun i j => ∫ v, IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) r i j
        ∂IncoherentPurity.Adaptive.pureHaar H) =
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),
          IncoherentPurity.Adaptive.permutationOp d r π)
    {a : Type} [Fintype a] (hd : 0 < Fintype.card a) (m : ℕ) (i j : Fin m → a) :
      Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure v) i j) (unifPure a) ∧
      (∫ v, tensorPower m (MixedCloning.Optimal.pure v) i j ∂unifPure a) =
        (1 / (∏ k : Fin m, (Fintype.card a + (k : ℕ) : ℂ))) * ∑ π, permMatrix m π i j := by
  classical
  let D := Fintype.card a
  let e := Fintype.equivFin a
  let vMap := fun v : Fin D → ℂ => fun x : a => v (e x)
  have hvMap : Measurable vMap := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let ν := IncoherentPurity.Adaptive.pureHaar (normalizedHaarBasis D)
  have hν : unifPure a = ν.map vMap := by
    unfold ν IncoherentPurity.Adaptive.pureHaar
    rw [dif_pos hd, unifPure, dif_pos hd]
    dsimp only [normalizedHaarBasis]
    rw [map_cast_measure (unitary_measure_eq D)]
    rw [Measure.map_map hvMap]
    · congr 1
      funext U x
      simp [vMap, e, Matrix.col]
    · exact (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _).measurable
  obtain ⟨hInt, hEq⟩ := hHaar hd (normalizedHaarBasis D) m
  have hf (v : Fin D → ℂ) : tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j =
      IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) m (e ∘ i) (e ∘ j) := rfl
  have hm : Measurable (fun v : a → ℂ => tensorPower m (MixedCloning.Optimal.pure v) i j) := by
    simp only [tensorPower, MixedCloning.Optimal.pure]
    fun_prop
  rw [hν]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hvMap.aemeasurable).mpr ?_, ?_⟩
  · change Integrable (fun v => tensorPower m (MixedCloning.Optimal.pure (vMap v)) i j) ν
    simp_rw [hf]
    exact hInt (e ∘ i) (e ∘ j)
  · rw [integral_map hvMap.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hf]
    have hentry := congrFun (congrFun hEq (e ∘ i)) (e ∘ j)
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_prod, Complex.ofReal_add,
      Complex.ofReal_natCast] at hentry
    rw [hentry]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hperm : (e ∘ i) = (e ∘ j) ∘ π.symm ↔ i = j ∘ π.symm := by
      constructor
      · intro h
        funext t
        exact e.injective (congrFun h t)
      · rintro rfl
        rfl
    simp [IncoherentPurity.Adaptive.permutationOp, permMatrix, hperm]

end SpecBeyondKW.Theorem48

open SpecBeyondKW.Theorem48

open SpecBeyondKW

private theorem SpecBeyondKW.theorem_4_8 (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ : Fin d × Fin r → ℂ) (hψ : IsPurification ρ ψ) :
    mixJoint d r n ψ {p | RelErr 432 n ρ (mixEst n p.2)} ≥ ENNReal.ofReal 0.99 := by
  obtain ⟨hd, hr⟩ := purification_dims hρ hψ
  refine relative_error_of_unbiased_subgamma d r n hd hn hrd ρ hρ ψ hψ fun O _ _ => ?_
  refine mixJoint_rtr_mean_of_weighted_gps n ρ hρ ψ hψ ?_ O
  intro u hu x y
  have hD : 0 < Fintype.card (Fin d × Fin r) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos hd hr
  have hM := transportHaarMoments @HKOT23.BHH.local_haar_moments hD
  exact weighted_gps_mean n hn hD u hu x y (fun m i j => (hM m i j).1) (fun m i j => (hM m i j).2)

end

noncomputable section

open Matrix MeasureTheory SpecBeyondKW MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

private theorem mixEst_isHermitian {d r : ℕ} (n : ℕ) (v : Fin d × Fin r → ℂ) :
    (mixEst n v).IsHermitian := by
  have hp : (pure v).IsHermitian := IsHermitian.ext fun i j => by
    simp [MixedCloning.Optimal.pure, mul_comm]
  have hGPS : (gpsEst n v).IsHermitian := by
    unfold gpsEst
    exact (hp.smul (by simp [IsSelfAdjoint])).sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  refine IsHermitian.ext fun i j => ?_
  change star (∑ z : Fin r, gpsEst n v (j, z) (i, z)) = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun z _ => hGPS.apply (i, z) (j, z)

private theorem normSq_dot {d : ℕ} (v : Fin d → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem expect_real_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ) (x : Fin d → ℂ) : expect A ((s : ℂ) • x) = s ^ 2 * expect A x := by
  unfold expect
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_smul, smul_dotProduct,
    dotProduct_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem spec_le_of_relErr {d n : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : RelErr 432 n A B) (i : Fin d) :
    spec B i ≤ spec A i + 432 * Real.sqrt ((d / n : ℝ) * (spec A i + d / n)) := by
  let j := Fin.cast (Fintype.card_fin d).symm i
  obtain ⟨V, hV, hB_lower⟩ :=
    (QuantumOnePCA369.PauliPCA.hermitian_courant_fischer B hB j).2
  obtain ⟨x, hxV, hx0, hxA⟩ :=
    (QuantumOnePCA369.PauliPCA.hermitian_courant_fischer A hA j).1 V hV.ge
  let q : ℝ := ∑ k, ‖x k‖ ^ 2
  have hq : 0 < q := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx0
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩
  have hscale : (Real.sqrt q)⁻¹ ^ 2 * q = 1 := by
    rw [inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
  let w := ((↑((Real.sqrt q)⁻¹) : ℂ)) • x
  have hw : IsUnitVec w := by
    rw [IsUnitVec, ← normSq_dot]
    have hunit : (star w ⬝ᵥ w).re = expect 1 w := by simp [expect]
    rw [hunit, expect_real_smul]
    simpa [expect, normSq_dot, q] using hscale
  have hqa : expect A x ≤ spec A i * q := by
    simpa [expect, spec, hA, j, normSq_dot, q] using hxA
  have hqb : spec B i * q ≤ expect B x := by
    simpa [expect, spec, hB, j, normSq_dot, q] using hB_lower x hxV
  have ha : expect A w ≤ spec A i := by
    rw [expect_real_smul]
    calc
      _ ≤ (Real.sqrt q)⁻¹ ^ 2 * (spec A i * q) := mul_le_mul_of_nonneg_left hqa (sq_nonneg _)
      _ = _ := by rw [mul_left_comm, hscale, mul_one]
  have hb : spec B i ≤ expect B w := by
    rw [expect_real_smul]
    calc
      _ = (Real.sqrt q)⁻¹ ^ 2 * (spec B i * q) := by rw [mul_left_comm, hscale, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hqb (sq_nonneg _)
  have herr := (le_abs_self _).trans (h w hw)
  simp only [expect, sub_mulVec, dotProduct_sub, Complex.sub_re] at herr
  change expect B w - expect A w ≤
    432 * Real.sqrt ((d / n : ℝ) * (expect A w + d / n)) at herr
  have hs : Real.sqrt ((d / n : ℝ) * (expect A w + d / n)) ≤
      Real.sqrt ((d / n : ℝ) * (spec A i + d / n)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add_left ha _) (by positivity))
  linarith only [ha, hb, herr, hs]

theorem solution (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) :
    mixJoint d r n ψ₀ {p | ∀ i : Fin d,
      spec (mixEst n p.2) i ≤ spec ρ i + 432 * Real.sqrt ((d / n : ℝ) * (spec ρ i + d / n))} ≥
      ENNReal.ofReal 0.99 := by
  refine (SpecBeyondKW.theorem_4_8 d r n hn hrd ρ hρ ψ₀ hψ₀).trans (measure_mono ?_)
  intro p hp i
  exact spec_le_of_relErr hρ.1.isHermitian (mixEst_isHermitian n p.2) hp i

end

-- Prove2me | solution 1 for QMatVecLB.CO2.good_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:57:57.533134+00:00
-- url     : https://prove2.me/submissions/c4c1c57f-578d-4b30-8e85-0d36053c43ff

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core
open MeasureTheory ProbabilityTheory
noncomputable section
namespace QMatVecLB.CO2.Core
abbrev gvec (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
end QMatVecLB.CO2.Core
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
noncomputable section
namespace QMatVecLB.CO2.Core
theorem cb_orth_norm_sq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) (v : Fin d → ℝ) :
    (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hH,
    Matrix.one_mulVec, dotProduct_comm]
def cbOrthLIE {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toLinearEquiv := LinearEquiv.ofLinear (Matrix.toEuclideanLin H) (Matrix.toEuclideanLin Hᵀ)
      (by
        have hH' : H * Hᵀ = 1 := mul_eq_one_comm.mp hH
        ext v i; simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec, hH'])
      (by ext v i; simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec, hH])
    norm_map' := by
      intro v
      have h := cb_orth_norm_sq H hH (WithLp.ofLp v)
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simpa [Matrix.toEuclideanLin_apply, dotProduct, sq] using h }
theorem gvec_map_mulVec {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) :
    (gvec d).map (fun a => H *ᵥ a) = gvec d := by
  have h0 : (gvec d).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    map_pi_eq_stdGaussian
  have key : (fun a => H *ᵥ a) =
      (WithLp.ofLp ∘ (cbOrthLIE H hH) ∘ (WithLp.toLp 2) : (Fin d → ℝ) → (Fin d → ℝ)) := by
    ext a i; simp [cbOrthLIE, Matrix.toEuclideanLin_apply]
  have hm1 : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
  have hm2 : Measurable (cbOrthLIE H hH) := (cbOrthLIE H hH).continuous.measurable
  have hm3 : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) := by fun_prop
  calc (gvec d).map (fun a => H *ᵥ a)
      = (((gvec d).map (WithLp.toLp 2)).map (cbOrthLIE H hH)).map WithLp.ofLp := by
        rw [Measure.map_map hm2 hm1, Measure.map_map hm3 (hm2.comp hm1), key]
    _ = (stdGaussian (EuclideanSpace ℝ (Fin d))).map WithLp.ofLp := by
        rw [h0, stdGaussian_map]
    _ = gvec d := by
        rw [← h0, Measure.map_map hm3 hm1]
        have : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := by
          ext; rfl
        rw [this, Measure.map_id]
abbrev cbGpair (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n × Fin n => gaussianReal 0 1)
abbrev cbGmat (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => gaussianReal 0 1))
theorem cbGmat_eq_map_curry (n : ℕ) :
    cbGmat n = (cbGpair n).map (MeasurableEquiv.curry (Fin n) (Fin n) ℝ) := by
  have h := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin n) => gaussianReal (0 : ℝ) 1)
  simp only [Measure.infinitePi_eq_pi] at h
  rw [h]
theorem cbGmat_map_transpose (n : ℕ) :
    (cbGmat n).map (fun A : Fin n → Fin n → ℝ => fun i j => A j i) = cbGmat n := by
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => ℝ) (Equiv.prodComm (Fin n) (Fin n))
  have hswap : ∀ x : Fin n × Fin n → ℝ, e x = fun p => x p.swap := by
    intro x; ext ⟨i, j⟩
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n × Fin n => ℝ)
      (Equiv.prodComm (Fin n) (Fin n)) x (j, i)
    simpa [e] using this
  have hpres : (cbGpair n).map e = cbGpair n :=
    (measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => gaussianReal 0 1)
      (Equiv.prodComm (Fin n) (Fin n))).map_eq
  have hc : Measurable (MeasurableEquiv.curry (Fin n) (Fin n) ℝ) :=
    (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable
  have ht' : Measurable (fun A : Fin n → Fin n → ℝ => fun i j => A j i) := by fun_prop
  rw [cbGmat_eq_map_curry, Measure.map_map ht' hc]
  conv_rhs => rw [← hpres, Measure.map_map hc e.measurable]
  congr 1
theorem gaussMat_map_transpose (n : ℕ) :
    (gaussMat n).map (fun A : RMat n => Aᵀ) = gaussMat n :=
  cbGmat_map_transpose n
theorem cbGmat_eq_pi_gvec (n : ℕ) : cbGmat n = Measure.pi (fun _ : Fin n => gvec n) := rfl
theorem cbGmat_map_rowsMulVec {n : ℕ} (H : RMat n) (hH : Hᵀ * H = 1) :
    (cbGmat n).map (fun B : Fin n → Fin n → ℝ => fun j => H *ᵥ B j) = cbGmat n := by
  have : ∀ _ : Fin n, SigmaFinite ((gvec n).map (fun a => H *ᵥ a)) := by
    intro _; rw [gvec_map_mulVec H hH]; infer_instance
  rw [cbGmat_eq_pi_gvec, Measure.pi_map_pi (fun _ => by fun_prop)]
  simp_rw [gvec_map_mulVec H hH]
theorem gaussMat_map_mul_left {n : ℕ} (H : RMat n) (hH : Hᵀ * H = 1) :
    (gaussMat n).map (fun A : RMat n => H * A) = gaussMat n := by
  change @Measure.map (Fin n → Fin n → ℝ) (Fin n → Fin n → ℝ) _ _
    (fun A : Fin n → Fin n → ℝ => fun i j => ∑ k, H i k * A k j) (cbGmat n) = cbGmat n
  have hT : Measurable (fun A : Fin n → Fin n → ℝ => fun i j => A j i) := by fun_prop
  have hR : Measurable (fun B : Fin n → Fin n → ℝ => fun j => H *ᵥ B j) := by
    apply measurable_pi_lambda; intro j
    exact (Continuous.measurable (by fun_prop : Continuous (fun a : Fin n → ℝ => H *ᵥ a))).comp
      (measurable_pi_apply j)
  have hfac : (fun A : Fin n → Fin n → ℝ => fun i j => ∑ k, H i k * A k j) =
      (fun A : Fin n → Fin n → ℝ => fun i j => A j i) ∘
        (fun B : Fin n → Fin n → ℝ => fun j => H *ᵥ B j) ∘
          (fun A : Fin n → Fin n → ℝ => fun i j => A j i) := by
    ext A i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hfac, ← Measure.map_map hT (hR.comp hT), ← Measure.map_map hR hT, cbGmat_map_transpose,
    cbGmat_map_rowsMulVec H hH, cbGmat_map_transpose]
theorem integral_gaussMat_row {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (i : Fin (m + 1)) (F : RMat (m + 1) → E)
    (hF : Integrable F (gaussMat (m + 1))) :
    ∫ A, F A ∂gaussMat (m + 1) =
      ∫ A, (∫ a, F (Matrix.updateRow A i a) ∂gvec (m + 1)) ∂gaussMat (m + 1) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin (m + 1) → ℝ) i
  have hmp : MeasurePreserving e (cbGmat (m + 1))
      ((gvec (m + 1)).prod (Measure.pi fun _ : Fin m => gvec (m + 1))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gvec (m + 1)) i
  have hsymm := hmp.symm
  have hes : ∀ (a : Fin (m + 1) → ℝ) (R : Fin m → Fin (m + 1) → ℝ),
      e.symm (a, R) = Fin.insertNth i a R := fun a R => rfl
  have hupd : ∀ (b a : Fin (m + 1) → ℝ) (R : Fin m → Fin (m + 1) → ℝ),
      Matrix.updateRow ((e.symm (b, R) : Fin (m + 1) → Fin (m + 1) → ℝ) : RMat (m + 1)) i a =
        (e.symm (a, R) : Fin (m + 1) → Fin (m + 1) → ℝ) := by
    intro b a R
    rw [hes, hes]
    exact Fin.update_insertNth (α := fun _ => Fin (m + 1) → ℝ) i b a R
  change ∫ A, F A ∂(cbGmat (m + 1)) = ∫ A, (∫ a, F (Matrix.updateRow A i a) ∂gvec (m + 1)) ∂(cbGmat (m + 1))
  rw [← hsymm.integral_comp' (g := F),
    ← hsymm.integral_comp' (g := fun A => ∫ a, F (Matrix.updateRow A i a) ∂gvec (m + 1))]
  have hint : Integrable (fun p => F (e.symm p))
      ((gvec (m + 1)).prod (Measure.pi fun _ : Fin m => gvec (m + 1))) := by
    have := (hsymm.integrable_comp_emb e.symm.measurableEmbedding (g := F)).mpr hF
    exact this
  rw [integral_prod_symm _ hint]
  simp_rw [hupd]
  rw [integral_fun_snd (fun R => ∫ a, F (e.symm (a, R)) ∂gvec (m + 1))]
  simp
end QMatVecLB.CO2.Core
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix Real
set_option autoImplicit false
noncomputable section
namespace QMatVecLB.CO2.TAIL
open QMatVecLB.CO2 QMatVecLB.CO2.Core Matrix
instance tlBorel (n : ℕ) : BorelSpace (RMat n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))
theorem tl_integral_exp_sq : ∫ x, Real.exp (x ^ 2 / 4) ∂(gaussianReal 0 1) = √2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (x ^ 2 / 4) =
      (√(2 * π))⁻¹ * Real.exp (-(1 / 4) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian]
  have h2 : π / (1 / 4) = 2 * (2 * π) := by ring
  have : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [h2, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) (2 * π), mul_left_comm, inv_mul_cancel₀ this, mul_one]
theorem tl_integrable_exp_sq :
    Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
  by_contra h
  have h0 := integral_undef h
  rw [tl_integral_exp_sq] at h0
  have : (0 : ℝ) < √2 := by positivity
  linarith
theorem tl_gauss_ball (ε : ℝ) (hε : 0 ≤ ε) :
    gaussianReal 0 1 {x | |x| < ε} ≤ ENNReal.ofReal ε := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have hb : ∀ x, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := by
    intro x
    rw [gaussianPDF]
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal]
    have h1 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        apply div_nonpos_of_nonpos_of_nonneg
        · nlinarith [sq_nonneg (x - 0)]
        · positivity)
    have h2 : (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ √(2 * π * ((1 : NNReal) : ℝ)) := by
        have h4 : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        calc (2 : ℝ) = √4 := h4.symm
          _ ≤ _ := Real.sqrt_le_sqrt (by push_cast; nlinarith [Real.pi_gt_three])
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) this
    have h3 : 0 ≤ (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
    calc (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))
        ≤ (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ 1 / 2 := by linarith
  calc ∫⁻ x in {x | |x| < ε}, gaussianPDF 0 1 x
      ≤ ∫⁻ x in {x : ℝ | |x| < ε}, ENNReal.ofReal (1 / 2) := lintegral_mono hb
    _ = ENNReal.ofReal (1 / 2) * volume {x : ℝ | |x| < ε} := setLIntegral_const _ _
    _ = ENNReal.ofReal ε := by
      have : {x : ℝ | |x| < ε} = Set.Ioo (-ε) ε := by ext x; simp [abs_lt]
      rw [this, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
theorem tl_dot_self_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
theorem tl_householder {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∃ H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Hᵀ * H = 1 ∧
      H *ᵥ g = Pi.single 0 (√(g ⬝ᵥ g)) := by
  set r := √(g ⬝ᵥ g) with hr
  have hrr : r * r = g ⬝ᵥ g := Real.mul_self_sqrt (tl_dot_self_nonneg g)
  set v : Fin (m + 1) → ℝ := g - Pi.single 0 r with hv
  have hvg : v ⬝ᵥ v = 2 * (v ⬝ᵥ g) := by
    simp only [hv, sub_dotProduct, dotProduct_sub, single_dotProduct, dotProduct_single]
    simp only [Pi.sub_apply, Pi.single_eq_same]
    rw [← hrr]; ring
  by_cases hc : v ⬝ᵥ v = 0
  · refine ⟨1, by simp, ?_⟩
    have h0 : v = 0 := dotProduct_self_eq_zero.1 hc
    rw [Matrix.one_mulVec]
    have := congrArg (· + Pi.single 0 r) h0
    simpa [hv] using this
  · set c : ℝ := 2 / (v ⬝ᵥ v) with hcdef
    set P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := vecMulVec v v with hP
    have hPP : P * P = (v ⬝ᵥ v) • P := by
      rw [hP, vecMulVec_mul_vecMulVec]
      ext i j; simp [vecMulVec_apply]; ring
    have hPt : Pᵀ = P := by rw [hP, transpose_vecMulVec]
    have hcc : 2 * c - c * c * (v ⬝ᵥ v) = 0 := by
      rw [hcdef]; field_simp; ring
    refine ⟨1 - c • P, ?_, ?_⟩
    · rw [transpose_sub, transpose_smul, transpose_one, hPt]
      have : (1 - c • P) * (1 - c • P) = 1 - (2 * c - c * c * (v ⬝ᵥ v)) • P := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hPP,
          smul_smul, sub_smul, mul_smul]
        module
      rw [this, hcc, zero_smul, sub_zero]
    · rw [sub_mulVec, one_mulVec, smul_mulVec, hP, vecMulVec_mulVec, op_smul_eq_smul,
        smul_smul]
      have hvg0 : v ⬝ᵥ g ≠ 0 := by intro h0; apply hc; rw [hvg, h0, mul_zero]
      have : c * (v ⬝ᵥ g) = 1 := by rw [hcdef, hvg]; field_simp
      rw [this, one_smul, hv]; abel
theorem tl_gvec_ball {m : ℕ} (h : Fin (m + 1) → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    gvec (m + 1) {a | (a ⬝ᵥ h) ^ 2 < ε ^ 2 * (h ⬝ᵥ h)} ≤ ENNReal.ofReal ε := by
  obtain ⟨H, hH, hHh⟩ := tl_householder h
  have hK : (Hᵀ)ᵀ * Hᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hH
  have hmeas : MeasurableSet {a : Fin (m + 1) → ℝ | (a ⬝ᵥ h) ^ 2 < ε ^ 2 * (h ⬝ᵥ h)} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [← gvec_map_mulVec Hᵀ hK, Measure.map_apply (by fun_prop) hmeas]
  set r := √(h ⬝ᵥ h)
  have hrr : r * r = h ⬝ᵥ h := Real.mul_self_sqrt (tl_dot_self_nonneg h)
  have hsub : (fun a => Hᵀ *ᵥ a) ⁻¹' {a | (a ⬝ᵥ h) ^ 2 < ε ^ 2 * (h ⬝ᵥ h)} ⊆
      (fun a : Fin (m + 1) → ℝ => a 0) ⁻¹' {x | |x| < ε} := by
    intro a ha
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at ha ⊢
    have h1 : (Hᵀ *ᵥ a) ⬝ᵥ h = a 0 * r := by
      rw [mulVec_transpose, ← dotProduct_mulVec, hHh, dotProduct_single]
    rw [h1, ← hrr] at ha
    have h2 : a 0 ^ 2 * (r * r) < ε ^ 2 * (r * r) := by nlinarith [ha]
    have h3 : a 0 ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_right h2 (mul_self_nonneg r)
    exact abs_lt_of_sq_lt_sq h3 hε
  have hmp := measurePreserving_eval (fun _ : Fin (m + 1) => gaussianReal 0 1) 0
  have hs : MeasurableSet {x : ℝ | |x| < ε} := measurableSet_lt (by fun_prop) measurable_const
  calc _ ≤ gvec (m + 1) ((fun a : Fin (m + 1) → ℝ => a 0) ⁻¹' {x | |x| < ε}) := measure_mono hsub
    _ = gaussianReal 0 1 {x | |x| < ε} := hmp.measure_preimage hs.nullMeasurableSet
    _ ≤ ENNReal.ofReal ε := tl_gauss_ball ε hε
theorem tl_frob (n : ℕ) :
    (gaussMat n).real {A : RMat n | 2 * (n : ℝ) ^ 2 < ∑ i, ∑ j, A i j ^ 2} ≤
      √2 ^ (n * n) / Real.exp ((n : ℝ) ^ 2 / 2) := by
  set G : RMat n → ℝ := fun A => ∏ i, ∏ j, Real.exp (A i j ^ 2 / 4) with hG
  have hint : Integrable G (gaussMat n) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (x : Fin n → ℝ) => ∏ j, Real.exp (x j ^ 2 / 4))
      (fun _ => Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) => Real.exp (t ^ 2 / 4))
        (fun _ => tl_integrable_exp_sq))
  have hval : ∫ A, G A ∂gaussMat n = √2 ^ (n * n) := by
    have h1 := integral_fintype_prod_eq_prod
      (fun (_ : Fin n) (x : Fin n → ℝ) => ∏ j, Real.exp (x j ^ 2 / 4))
      (μ := fun _ : Fin n => Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    have h2 := integral_fintype_prod_eq_prod (fun (_ : Fin n) (t : ℝ) => Real.exp (t ^ 2 / 4))
      (μ := fun _ : Fin n => gaussianReal 0 1)
    simp only [h2, tl_integral_exp_sq, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h1
    rw [← pow_mul] at h1
    exact h1
  have hG0 : ∀ A, 0 ≤ G A := fun A =>
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le
  have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hG0) hint
    (Real.exp ((n : ℝ) ^ 2 / 2))
  rw [hval] at hmk
  have hsub : {A : RMat n | 2 * (n : ℝ) ^ 2 < ∑ i, ∑ j, A i j ^ 2} ⊆
      {A | Real.exp ((n : ℝ) ^ 2 / 2) ≤ G A} := by
    intro A hA
    simp only [Set.mem_setOf_eq, hG] at hA ⊢
    simp_rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    have : ∑ i, ∑ j, A i j ^ 2 / 4 = (∑ i, ∑ j, A i j ^ 2) / 4 := by simp [Finset.sum_div]
    rw [this]; linarith
  have hpos := Real.exp_pos ((n : ℝ) ^ 2 / 2)
  rw [le_div_iff₀ hpos]
  calc _ ≤ (gaussMat n).real {A | Real.exp ((n : ℝ) ^ 2 / 2) ≤ G A} *
        Real.exp ((n : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) hpos.le
    _ ≤ _ := by linarith [hmk]
theorem tl_frob_bound (n : ℕ) (hn : 1 ≤ n) :
    √2 ^ (n * n) / Real.exp ((n : ℝ) ^ 2 / 2) ≤ (120 / (3 / 20) ^ 5) / (n : ℝ) ^ 5 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ Real.exp (7 / 10) := by
    have := Real.log_two_lt_d9
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (7 / 10) := Real.exp_le_exp.2 (by linarith)
  have hs : √2 ≤ Real.exp (7 / 20) := by
    have he : Real.exp (7 / 10) = Real.exp (7 / 20) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    calc √2 ≤ √(Real.exp (7 / 10)) := Real.sqrt_le_sqrt h2
      _ = Real.exp (7 / 20) := by rw [he, Real.sqrt_sq (Real.exp_pos _).le]
  have hp : √2 ^ (n * n) ≤ Real.exp (((n * n : ℕ) : ℝ) * (7 / 20)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs _
  have hpos := Real.exp_pos ((n : ℝ) ^ 2 / 2)
  have hq : √2 ^ (n * n) / Real.exp ((n : ℝ) ^ 2 / 2) ≤ Real.exp (-((3 / 20) * n)) := by
    rw [div_le_iff₀ hpos, ← Real.exp_add]
    refine hp.trans (Real.exp_le_exp.2 ?_)
    push_cast; nlinarith
  refine hq.trans ?_
  have hx := Real.pow_div_factorial_le_exp (x := (3 / 20) * (n : ℝ)) (by positivity) 5
  norm_num [Nat.factorial] at hx
  have hx0 : 0 < ((3 / 20) * (n : ℝ)) ^ 5 / 120 := by positivity
  rw [Real.exp_neg]
  calc (Real.exp ((3 / 20) * n))⁻¹ ≤ (((3 / 20) * (n : ℝ)) ^ 5 / 120)⁻¹ := by
        apply inv_anti₀ hx0; convert hx using 1
    _ = _ := by rw [mul_pow]; field_simp
theorem tl_pi_drop0 {m : ℕ} {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : Fin (m + 1) => ν)).map (fun x i => x (Fin.succ i)) =
      Measure.pi (fun _ : Fin m => ν) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
  have hf : (fun (x : Fin (m + 1) → X) (i : Fin m) => x i.succ) =
      Prod.snd ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0) := by
    funext x i; rfl
  rw [hf, ← Measure.map_map measurable_snd (MeasurableEquiv.measurable _), hmp.map_eq,
    Measure.map_snd_prod, measure_univ, one_smul]
theorem tl_gaussMat_sub_map (m : ℕ) :
    (gaussMat (m + 1)).map (fun B : RMat (m + 1) => (B.submatrix Fin.succ Fin.succ : RMat m)) =
      gaussMat m := by
  change Measure.map (fun B : Fin (m + 1) → Fin (m + 1) → ℝ => fun i j => B i.succ j.succ)
      (Measure.pi fun _ : Fin (m + 1) => Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1) =
    Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin m => gaussianReal 0 1
  have h1 : (fun B : Fin (m + 1) → Fin (m + 1) → ℝ => fun (i j : Fin m) => B i.succ j.succ) =
      (fun (C : Fin m → Fin (m + 1) → ℝ) (i : Fin m) =>
        (fun (r : Fin (m + 1) → ℝ) (j : Fin m) => r j.succ) (C i)) ∘
      (fun (B : Fin (m + 1) → Fin (m + 1) → ℝ) (i : Fin m) => B i.succ) := by
    funext B i j; rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), tl_pi_drop0]
  have : ∀ _ : Fin m, SigmaFinite ((Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).map
      (fun (r : Fin (m + 1) → ℝ) (j : Fin m) => r j.succ)) := fun _ => by
    rw [tl_pi_drop0]; infer_instance
  refine (Measure.pi_map_pi (f := fun (_ : Fin m) (r : Fin (m + 1) → ℝ) (j : Fin m) => r j.succ)
    (fun _ => (measurable_pi_lambda _ (fun j => measurable_pi_apply _)).aemeasurable)).trans ?_
  congr 1; funext i; exact tl_pi_drop0 _
theorem tl_row_set {m : ℕ} (i : Fin (m + 1)) (T : Set (RMat (m + 1))) (hT : MeasurableSet T) :
    (gaussMat (m + 1)).real T =
      ∫ B, (gvec (m + 1)).real {a | Matrix.updateRow B i a ∈ T} ∂gaussMat (m + 1) := by
  have hF : Integrable (T.indicator (1 : RMat (m + 1) → ℝ)) (gaussMat (m + 1)) :=
    (integrable_const 1).indicator hT
  have h := integral_gaussMat_row i _ hF
  rw [integral_indicator_one hT] at h
  rw [h]
  congr 1; funext B
  have hmeas : Measurable (fun a : Fin (m + 1) → ℝ => Matrix.updateRow B i a) := by
    change Measurable (fun a : Fin (m + 1) → ℝ =>
      Function.update (B : Fin (m + 1) → Fin (m + 1) → ℝ) i a)
    exact measurable_update _
  change _ = (gvec (m + 1)).real ((fun a => Matrix.updateRow B i a) ⁻¹' T)
  rw [← integral_indicator_one (hmeas hT)]
  rfl
theorem tl_adj_updateRow0 {m : ℕ} (B : RMat (m + 1)) (a : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    adjugate (updateRow B 0 a) j 0 = adjugate B j 0 := by
  rw [adjugate_apply, adjugate_apply, updateRow_idem]
theorem tl_det_updateRow0 {m : ℕ} (B : RMat (m + 1)) (a : Fin (m + 1) → ℝ) :
    (updateRow B 0 a).det = a ⬝ᵥ (fun j : Fin (m + 1) => adjugate B j 0) := by
  have h := congrFun (congrFun (mul_adjugate (updateRow B 0 a)) 0) 0
  simp only [mul_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, updateRow_self,
    tl_adj_updateRow0] at h
  rw [← h]; rfl
theorem tl_adj00 {m : ℕ} (B : RMat (m + 1)) :
    adjugate B 0 0 = (B.submatrix Fin.succ Fin.succ).det := by
  rw [adjugate_fin_succ_eq_det_submatrix]; simp
theorem tl_gvec_perp_null {m : ℕ} (w : Fin (m + 1) → ℝ) (hw : w ≠ 0) :
    gvec (m + 1) {a | a ⬝ᵥ w = 0} = 0 := by
  have hpos : 0 < w ⬝ᵥ w := lt_of_le_of_ne (tl_dot_self_nonneg w)
    (fun h => hw (dotProduct_self_eq_zero.1 h.symm))
  apply le_antisymm _ (by simp)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [zero_add]
  calc _ ≤ gvec (m + 1) {a | (a ⬝ᵥ w) ^ 2 < (ε : ℝ) ^ 2 * (w ⬝ᵥ w)} := measure_mono (fun a ha => by
          simp only [Set.mem_setOf_eq] at ha ⊢
          rw [ha, zero_pow two_ne_zero]
          exact mul_pos (pow_pos (by exact_mod_cast hε) 2) hpos)
    _ ≤ ENNReal.ofReal ε := tl_gvec_ball w ε ε.2
    _ = ε := ENNReal.ofReal_coe_nnreal
theorem tl_measReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans (by simp)
theorem tl_det_null : ∀ m : ℕ, gaussMat m {B : RMat m | B.det = 0} = 0
  | 0 => by
      have : {B : RMat 0 | B.det = 0} = ∅ := by ext B; simp [Matrix.det_fin_zero]
      rw [this, measure_empty]
  | m + 1 => by
      have ih := tl_det_null m
      have hT : MeasurableSet {B : RMat (m + 1) | B.det = 0} :=
        measurableSet_eq_fun (continuous_id.matrix_det).measurable measurable_const
      have hS : Measurable (fun B : RMat (m + 1) => (B.submatrix Fin.succ Fin.succ : RMat m)) :=
        (continuous_id.matrix_submatrix _ _).measurable
      have hD : MeasurableSet {C : RMat m | C.det = 0} :=
        measurableSet_eq_fun (continuous_id.matrix_det).measurable measurable_const
      have hS' : MeasurableSet {B : RMat (m + 1) | (B.submatrix Fin.succ Fin.succ).det = 0} :=
        hS hD
      have hsubnull :
          gaussMat (m + 1) {B : RMat (m + 1) | (B.submatrix Fin.succ Fin.succ).det = 0} = 0 := by
        rw [← ih, ← tl_gaussMat_sub_map m, Measure.map_apply hS hD]; rfl
      have hreal : (gaussMat (m + 1)).real {B : RMat (m + 1) | B.det = 0} ≤ 0 := by
        rw [tl_row_set 0 _ hT]
        calc ∫ B, (gvec (m + 1)).real {a | updateRow B 0 a ∈ {B : RMat (m + 1) | B.det = 0}}
              ∂gaussMat (m + 1)
            ≤ ∫ B, ({B : RMat (m + 1) | (B.submatrix Fin.succ Fin.succ).det = 0}.indicator 1 B : ℝ)
              ∂gaussMat (m + 1) := by
              apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun B => measureReal_nonneg)
                ((integrable_const 1).indicator hS')
              refine Filter.Eventually.of_forall fun B => ?_
              by_cases hB : (B.submatrix Fin.succ Fin.succ).det = 0
              · dsimp only
                rw [Set.indicator_of_mem (show B ∈ {B : RMat (m + 1) |
                  (B.submatrix Fin.succ Fin.succ).det = 0} from hB)]
                exact tl_measReal_le_one _ _
              · dsimp only
                rw [Set.indicator_of_notMem (show B ∉ {B : RMat (m + 1) |
                  (B.submatrix Fin.succ Fin.succ).det = 0} from hB)]
                have hw : (fun j : Fin (m + 1) => adjugate B j 0) ≠ 0 := by
                  intro h0; apply hB; rw [← tl_adj00]; exact congrFun h0 0
                have : {a | updateRow B 0 a ∈ {B : RMat (m + 1) | B.det = 0}} =
                    {a | a ⬝ᵥ (fun j : Fin (m + 1) => adjugate B j 0) = 0} := by
                  ext a; simp only [Set.mem_setOf_eq, tl_det_updateRow0]
                rw [this, measureReal_def, tl_gvec_perp_null _ hw]; simp
          _ = 0 := by rw [integral_indicator_one hS', measureReal_def, hsubnull]; simp
      rw [measureReal_def] at hreal
      exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hreal ENNReal.toReal_nonneg)).resolve_right
        (measure_ne_top _ _)
theorem tl_cs {d : ℕ} (u v : Fin d → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa [dotProduct, sq] using h
theorem tl_int_sq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) ∧
    ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  refine ⟨hm.integrable_sq, ?_⟩
  have h := variance_eq_sub hm
  have h0 : ∫ x, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  rw [variance_id_gaussianReal, h0] at h
  have e : ∫ x, x ^ 2 ∂gaussianReal 0 1 = ∫ x, (id ^ 2 : ℝ → ℝ) x ∂gaussianReal 0 1 := rfl
  rw [e]
  norm_num at h
  linarith
theorem tl_int_dot (d : ℕ) : Integrable (fun g : Fin d → ℝ => g ⬝ᵥ g) (gvec d) ∧
    ∫ g, g ⬝ᵥ g ∂gvec d = d := by
  have hi : ∀ i : Fin d, Integrable (fun g : Fin d → ℝ => g i ^ 2) (gvec d) := fun i =>
    integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (f := fun x : ℝ => x ^ 2)
      tl_int_sq.1
  have he : (fun g : Fin d → ℝ => g ⬝ᵥ g) = fun g => ∑ i, g i ^ 2 := by
    funext g; simp [dotProduct, sq]
  rw [he]
  refine ⟨integrable_finset_sum _ (fun i _ => hi i), ?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i)]
  have : ∀ i : Fin d, ∫ g, g i ^ 2 ∂gvec d = 1 := fun i => by
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (f := fun x : ℝ => x ^ 2)
      (by fun_prop)]
    exact tl_int_sq.2
  simp [this]
theorem tl_orth_det {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) :
    H.det * H.det = 1 := by
  have := congrArg Matrix.det hH
  rwa [det_mul, det_transpose, det_one] at this
theorem tl_adj_orth {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) :
    adjugate H = H.det • Hᵀ := by
  have h := congrArg (fun M => Hᵀ * M) (mul_adjugate H)
  rwa [← Matrix.mul_assoc, hH, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
def tlW {m : ℕ} (B : RMat (m + 1)) : Fin (m + 1) → ℝ := fun j => adjugate B j 0
theorem tlW_updateRow {m : ℕ} (B : RMat (m + 1)) (a : Fin (m + 1) → ℝ) :
    tlW (updateRow B 0 a) = tlW B := funext fun j => tl_adj_updateRow0 B a j
theorem tl_det_updateRow0' {m : ℕ} (B : RMat (m + 1)) (a : Fin (m + 1) → ℝ) :
    (updateRow B 0 a).det = a ⬝ᵥ tlW B := tl_det_updateRow0 B a
theorem tl_cont_tlW (m : ℕ) : Continuous (fun B : RMat (m + 1) => tlW B) :=
  continuous_pi fun j => (continuous_apply 0).comp ((continuous_apply j).comp
    continuous_id.matrix_adjugate)
theorem tl_cont_adjq {m : ℕ} (v : Fin (m + 1) → ℝ) :
    Continuous (fun B : RMat (m + 1) => (adjugate B *ᵥ v) ⬝ᵥ (adjugate B *ᵥ v)) :=
  ((continuous_id.matrix_adjugate).matrix_mulVec continuous_const).dotProduct
    ((continuous_id.matrix_adjugate).matrix_mulVec continuous_const)
theorem tl_cont_det2 {m : ℕ} (R : ℝ) : Continuous (fun B : RMat (m + 1) => R ^ 2 * B.det ^ 2) :=
  continuous_const.mul ((continuous_id.matrix_det).pow 2)
theorem tl_fixed_g {m : ℕ} (R : ℝ) (hR : 0 < R) (g : Fin (m + 1) → ℝ) :
    gaussMat (m + 1) {B : RMat (m + 1) | R ^ 2 * B.det ^ 2 < (adjugate B *ᵥ g) ⬝ᵥ (adjugate B *ᵥ g)}
      ≤ ENNReal.ofReal (√(g ⬝ᵥ g) / R) := by
  obtain ⟨H₀, hH₀, hH₀g⟩ := tl_householder g
  set r := √(g ⬝ᵥ g) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set H := H₀ᵀ with hHdef
  have hH : Hᵀ * H = 1 := by rw [hHdef, transpose_transpose]; exact mul_eq_one_comm.mp hH₀
  have hHg : Hᵀ *ᵥ g = Pi.single 0 r := by rw [hHdef, transpose_transpose]; exact hH₀g
  have hdd := tl_orth_det H hH
  have hE : MeasurableSet
      {B : RMat (m + 1) | R ^ 2 * B.det ^ 2 < (adjugate B *ᵥ g) ⬝ᵥ (adjugate B *ᵥ g)} :=
    measurableSet_lt (tl_cont_det2 R).measurable (tl_cont_adjq g).measurable
  have hmul : Measurable (fun B : RMat (m + 1) => H * B) :=
    (continuous_const.matrix_mul continuous_id).measurable
  rw [← gaussMat_map_mul_left H hH, Measure.map_apply hmul hE]
  have hsub : (fun B : RMat (m + 1) => H * B) ⁻¹'
      {B : RMat (m + 1) | R ^ 2 * B.det ^ 2 < (adjugate B *ᵥ g) ⬝ᵥ (adjugate B *ᵥ g)} ⊆
      {B : RMat (m + 1) | R ^ 2 * B.det ^ 2 < r ^ 2 * (tlW B ⬝ᵥ tlW B)} := by
    intro B hB
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hB ⊢
    have h1 : (H * B).det ^ 2 = B.det ^ 2 := by rw [det_mul, mul_pow, sq H.det, hdd, one_mul]
    have h2 : adjugate (H * B) *ᵥ g = (H.det * r) • tlW B := by
      rw [adjugate_mul_distrib, ← mulVec_mulVec, tl_adj_orth H hH, smul_mulVec, hHg, mulVec_smul,
        mulVec_single]
      ext j; simp [tlW, Matrix.col]; ring
    rw [h1, h2, smul_dotProduct, dotProduct_smul] at hB
    simp only [smul_eq_mul] at hB
    have : H.det * r * (H.det * r * (tlW B ⬝ᵥ tlW B)) = r ^ 2 * (tlW B ⬝ᵥ tlW B) := by
      have : H.det * r * (H.det * r * (tlW B ⬝ᵥ tlW B)) =
          (H.det * H.det) * r ^ 2 * (tlW B ⬝ᵥ tlW B) := by ring
      rw [this, hdd, one_mul]
    linarith
  refine (measure_mono hsub).trans ?_
  have hTm : MeasurableSet {B : RMat (m + 1) | R ^ 2 * B.det ^ 2 < r ^ 2 * (tlW B ⬝ᵥ tlW B)} :=
    measurableSet_lt (tl_cont_det2 R).measurable
      (continuous_const.mul ((tl_cont_tlW m).dotProduct (tl_cont_tlW m))).measurable
  have hreal : (gaussMat (m + 1)).real
      {B : RMat (m + 1) | R ^ 2 * B.det ^ 2 < r ^ 2 * (tlW B ⬝ᵥ tlW B)} ≤ r / R := by
    rw [tl_row_set 0 _ hTm]
    have hb : ∀ B : RMat (m + 1), (gvec (m + 1)).real {a | updateRow B 0 a ∈
        {B : RMat (m + 1) | R ^ 2 * B.det ^ 2 < r ^ 2 * (tlW B ⬝ᵥ tlW B)}} ≤ r / R := by
      intro B
      have hset : {a | updateRow B 0 a ∈
          {B : RMat (m + 1) | R ^ 2 * B.det ^ 2 < r ^ 2 * (tlW B ⬝ᵥ tlW B)}} ⊆
          {a | (a ⬝ᵥ tlW B) ^ 2 < (r / R) ^ 2 * (tlW B ⬝ᵥ tlW B)} := by
        intro a ha
        simp only [Set.mem_setOf_eq, tl_det_updateRow0', tlW_updateRow] at ha ⊢
        rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
        linarith
      have := (measure_mono hset).trans (tl_gvec_ball (tlW B) (r / R) (div_nonneg hr0 hR.le))
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hr0 hR.le) this
    calc ∫ B, (gvec (m + 1)).real {a | updateRow B 0 a ∈
          {B : RMat (m + 1) | R ^ 2 * B.det ^ 2 < r ^ 2 * (tlW B ⬝ᵥ tlW B)}} ∂gaussMat (m + 1)
        ≤ ∫ B, r / R ∂gaussMat (m + 1) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun B => measureReal_nonneg)
            (integrable_const _) (Filter.Eventually.of_forall hb)
      _ = r / R := by simp
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal
theorem tl_bad_B {m : ℕ} (R : ℝ) (B : RMat (m + 1)) (hdet : B.det ≠ 0)
    (y : Fin (m + 1) → ℝ) (hy : 4 * R ^ 2 * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) < y ⬝ᵥ y) :
    1 ≤ 2 * gvec (m + 1) {g | R ^ 2 * B.det ^ 2 < (adjugate B *ᵥ g) ⬝ᵥ (adjugate B *ᵥ g)} := by
  set M := adjugate B with hM
  set h : Fin (m + 1) → ℝ := Mᵀ *ᵥ y with hh
  set w := B *ᵥ y with hw
  have hMB : M * B = B.det • 1 := adjugate_mul B
  have hY : 0 < y ⬝ᵥ y :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (tl_dot_self_nonneg w)) hy
  have hhw : h ⬝ᵥ w = B.det * (y ⬝ᵥ y) := by
    rw [hh, hw, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hMB, smul_mulVec,
      one_mulVec, dotProduct_smul, smul_eq_mul]
  have hgh : ∀ g, (M *ᵥ g) ⬝ᵥ y = g ⬝ᵥ h := by
    intro g
    rw [hh, mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    exact dotProduct_comm _ _
  set E := {g : Fin (m + 1) → ℝ | R ^ 2 * B.det ^ 2 < (M *ᵥ g) ⬝ᵥ (M *ᵥ g)} with hEdef
  have hEm : MeasurableSet E := measurableSet_lt measurable_const
    ((continuous_const.matrix_mulVec continuous_id).dotProduct
      (continuous_const.matrix_mulVec continuous_id)).measurable
  have hsub : Eᶜ ⊆ {g | (g ⬝ᵥ h) ^ 2 < (1 / 2 : ℝ) ^ 2 * (h ⬝ᵥ h)} := by
    intro g hg
    simp only [hEdef, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hg
    simp only [Set.mem_setOf_eq]
    by_contra hc
    push_neg at hc
    set D2 := B.det ^ 2
    have hD : 0 < D2 := by positivity
    have k2 : (g ⬝ᵥ h) ^ 2 ≤ ((M *ᵥ g) ⬝ᵥ (M *ᵥ g)) * (y ⬝ᵥ y) := by
      rw [← hgh]; exact tl_cs _ _
    have k4 : D2 * (y ⬝ᵥ y) ^ 2 ≤ (h ⬝ᵥ h) * (w ⬝ᵥ w) := by
      have := tl_cs h w
      rw [hhw] at this
      calc D2 * (y ⬝ᵥ y) ^ 2 = (B.det * (y ⬝ᵥ y)) ^ 2 := by ring
        _ ≤ _ := this
    have hW := tl_dot_self_nonneg w
    have c1 : D2 * (y ⬝ᵥ y) ^ 2 ≤ 4 * (g ⬝ᵥ h) ^ 2 * (w ⬝ᵥ w) := by
      refine k4.trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hW
    have c2 : 4 * (g ⬝ᵥ h) ^ 2 * (w ⬝ᵥ w) ≤
        4 * (((M *ᵥ g) ⬝ᵥ (M *ᵥ g)) * (y ⬝ᵥ y)) * (w ⬝ᵥ w) :=
      mul_le_mul_of_nonneg_right (by linarith) hW
    have c3 : 4 * (((M *ᵥ g) ⬝ᵥ (M *ᵥ g)) * (y ⬝ᵥ y)) * (w ⬝ᵥ w) ≤
        4 * ((R ^ 2 * D2) * (y ⬝ᵥ y)) * (w ⬝ᵥ w) := by
      apply mul_le_mul_of_nonneg_right _ hW
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_right hg hY.le
    have hfin : D2 * (y ⬝ᵥ y) ^ 2 ≤ 4 * ((R ^ 2 * D2) * (y ⬝ᵥ y)) * (w ⬝ᵥ w) :=
      c1.trans (c2.trans c3)
    have hDY : 0 < D2 * (y ⬝ᵥ y) := mul_pos hD hY
    nlinarith [mul_pos hDY (sub_pos.2 hy)]
  have hc : gvec (m + 1) Eᶜ ≤ ENNReal.ofReal (1 / 2) :=
    (measure_mono hsub).trans (tl_gvec_ball h (1 / 2) (by norm_num))
  have hcr : (gvec (m + 1)).real Eᶜ ≤ 1 / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) hc
  rw [measureReal_compl hEm] at hcr
  have hu : (gvec (m + 1)).real Set.univ = 1 := by simp [measureReal_def]
  rw [hu] at hcr
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  rw [show (1 : ENNReal) = ENNReal.ofReal 1 by simp]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem tl_sqrt_le (x : ℝ) (hx : 0 ≤ x) : √x ≤ (1 + x) / 2 := by
  nlinarith [Real.sq_sqrt hx, sq_nonneg (√x - 1)]
theorem tl_sigma {m : ℕ} (R : ℝ) (hR : 0 < R) :
    gaussMat (m + 1) {B : RMat (m + 1) | B.det ≠ 0 ∧
        ∃ y, 4 * R ^ 2 * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) < y ⬝ᵥ y}
      ≤ ENNReal.ofReal ((1 + ((m + 1 : ℕ) : ℝ)) / R) := by
  set μ := gaussMat (m + 1)
  set ν := gvec (m + 1)
  set E : Set (RMat (m + 1) × (Fin (m + 1) → ℝ)) :=
    {p | R ^ 2 * p.1.det ^ 2 < (adjugate p.1 *ᵥ p.2) ⬝ᵥ (adjugate p.1 *ᵥ p.2)} with hEdef
  have hA : ∀ j k, Measurable (fun p : RMat (m + 1) × (Fin (m + 1) → ℝ) => adjugate p.1 j k) :=
    fun j k => ((continuous_apply k).comp ((continuous_apply j).comp
      continuous_id.matrix_adjugate)).measurable.comp measurable_fst
  have hv : ∀ j, Measurable (fun p : RMat (m + 1) × (Fin (m + 1) → ℝ) =>
      (adjugate p.1 *ᵥ p.2) j) := fun j => by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ (fun k _ => (hA j k).mul ((measurable_pi_apply k).comp
      measurable_snd))
  have hE : MeasurableSet E := by
    apply measurableSet_lt ((tl_cont_det2 (m := m) R).measurable.comp measurable_fst)
    simp only [dotProduct]
    exact Finset.measurable_sum _ (fun j _ => (hv j).mul (hv j))
  set S := {B : RMat (m + 1) | B.det ≠ 0 ∧ ∃ y, 4 * R ^ 2 * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) < y ⬝ᵥ y}
    with hSdef
  have hSo : IsOpen S := by
    have : S = {B : RMat (m + 1) | B.det ≠ 0} ∩
        ⋃ y : Fin (m + 1) → ℝ, {B | 4 * R ^ 2 * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) < y ⬝ᵥ y} := by
      ext B; simp [hSdef]
    rw [this]
    refine IsOpen.inter (isOpen_ne_fun (continuous_id.matrix_det) continuous_const)
      (isOpen_iUnion fun y => isOpen_lt ?_ continuous_const)
    exact continuous_const.mul ((continuous_id.matrix_mulVec continuous_const).dotProduct
      (continuous_id.matrix_mulVec continuous_const))
  have hS : MeasurableSet S := hSo.measurableSet
  have step1 : μ S ≤ ∫⁻ B, 2 * ν (Prod.mk B ⁻¹' E) ∂μ := by
    rw [← lintegral_indicator_one hS]
    apply lintegral_mono
    intro B
    by_cases hB : B ∈ S
    · rw [Set.indicator_of_mem hB, Pi.one_apply]
      obtain ⟨hdet, y, hy⟩ := hB
      exact tl_bad_B R B hdet y hy
    · rw [Set.indicator_of_notMem hB]; exact zero_le'
  have step2 : ∫⁻ B, 2 * ν (Prod.mk B ⁻¹' E) ∂μ = 2 * ∫⁻ g, μ ((fun B => (B, g)) ⁻¹' E) ∂ν := by
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hE), ← Measure.prod_apply hE,
      Measure.prod_apply_symm hE]
  have step3 : ∫⁻ g, μ ((fun B => (B, g)) ⁻¹' E) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal ((1 + g ⬝ᵥ g) / (2 * R)) ∂ν := by
    apply lintegral_mono
    intro g
    refine (tl_fixed_g R hR g).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ hR (by positivity)]
    have := tl_sqrt_le (g ⬝ᵥ g) (tl_dot_self_nonneg g)
    nlinarith
  have hint := tl_int_dot (m + 1)
  have hfi : Integrable (fun g : Fin (m + 1) → ℝ => (1 + g ⬝ᵥ g) / (2 * R)) ν :=
    ((integrable_const 1).add hint.1).div_const _
  have step4 : ∫⁻ g, ENNReal.ofReal ((1 + g ⬝ᵥ g) / (2 * R)) ∂ν =
      ENNReal.ofReal ((1 + ((m + 1 : ℕ) : ℝ)) / (2 * R)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall fun g => by
        have := tl_dot_self_nonneg g
        positivity)]
    congr 1
    rw [integral_div, integral_add (integrable_const 1) hint.1, hint.2]
    simp
  calc μ S ≤ 2 * ∫⁻ g, μ ((fun B => (B, g)) ⁻¹' E) ∂ν := step1.trans step2.le
    _ ≤ 2 * ENNReal.ofReal ((1 + ((m + 1 : ℕ) : ℝ)) / (2 * R)) := by
        rw [← step4]; gcongr
    _ = ENNReal.ofReal ((1 + ((m + 1 : ℕ) : ℝ)) / R) := by
        rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; field_simp
theorem tl_goodSet_meas (n : ℕ) : MeasurableSet (goodSet n) := by
  have : goodSet n = {A : RMat n | ∑ i, ∑ j, A i j ^ 2 ≤ 2 * (n : ℝ) ^ 2} ∩
      ⋂ y : Fin n → ℝ, {A : RMat n | ∑ i, y i ^ 2 ≤ (n : ℝ) ^ 12 * ∑ j, (∑ i, A i j * y i) ^ 2} := by
    ext A; simp only [goodSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
  rw [this]
  refine (IsClosed.inter (isClosed_le ?_ continuous_const)
    (isClosed_iInter fun y => isClosed_le continuous_const ?_)).measurableSet
  · exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (continuous_id.matrix_elem i j).pow 2
  · exact continuous_const.mul (continuous_finset_sum _ fun j _ => (continuous_finset_sum _
      fun i _ => (continuous_id.matrix_elem i j).mul continuous_const).pow 2)
theorem tl_main (m : ℕ) :
    (gaussMat (m + 1) (goodSet (m + 1))ᶜ).toReal ≤
      (120 / (3 / 20) ^ 5 + 4) / ((m + 1 : ℕ) : ℝ) ^ 5 := by
  have hN1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hN0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
  set R : ℝ := ((m + 1 : ℕ) : ℝ) ^ 6 / 2 with hRdef
  have hR : 0 < R := by positivity
  have h4R : 4 * R ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 12 := by rw [hRdef]; ring
  set F := {A : RMat (m + 1) | 2 * ((m + 1 : ℕ) : ℝ) ^ 2 < ∑ i, ∑ j, A i j ^ 2} with hF
  set Bad := {B : RMat (m + 1) | ∃ y, 4 * R ^ 2 * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) < y ⬝ᵥ y} with hBad
  have hsub : (goodSet (m + 1))ᶜ ⊆ F ∪ ((fun A : RMat (m + 1) => Aᵀ) ⁻¹' Bad) := by
    intro A hA
    simp only [goodSet, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le,
      not_forall] at hA
    rcases hA with h | ⟨y, hy⟩
    · left; exact h
    · right
      refine ⟨y, ?_⟩
      rw [h4R]
      have e1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = ∑ j, (∑ i, A i j * y i) ^ 2 := by
        simp only [dotProduct, mulVec, transpose_apply, sq]
      have e2 : y ⬝ᵥ y = ∑ i, y i ^ 2 := by simp only [dotProduct, sq]
      rw [e1, e2]; exact hy
  have hBo : IsOpen Bad := by
    have : Bad = ⋃ y : Fin (m + 1) → ℝ,
        {B : RMat (m + 1) | 4 * R ^ 2 * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) < y ⬝ᵥ y} := by
      ext B; simp only [hBad, Set.mem_iUnion, Set.mem_setOf_eq]
    rw [this]
    exact isOpen_iUnion fun y => isOpen_lt (continuous_const.mul
      ((continuous_id.matrix_mulVec continuous_const).dotProduct
        (continuous_id.matrix_mulVec continuous_const))) continuous_const
  have hT : Measurable (fun A : RMat (m + 1) => Aᵀ) := continuous_id.matrix_transpose.measurable
  have hBadT : gaussMat (m + 1) ((fun A : RMat (m + 1) => Aᵀ) ⁻¹' Bad) = gaussMat (m + 1) Bad := by
    have h := gaussMat_map_transpose (m + 1)
    calc gaussMat (m + 1) ((fun A : RMat (m + 1) => Aᵀ) ⁻¹' Bad)
        = ((gaussMat (m + 1)).map (fun A : RMat (m + 1) => Aᵀ)) Bad :=
          (Measure.map_apply hT hBo.measurableSet).symm
      _ = gaussMat (m + 1) Bad := by rw [h]
  have hBad2 : gaussMat (m + 1) Bad ≤ ENNReal.ofReal (4 / ((m + 1 : ℕ) : ℝ) ^ 5) := by
    have hBsub : Bad ⊆ {B : RMat (m + 1) | B.det = 0} ∪ {B : RMat (m + 1) | B.det ≠ 0 ∧
        ∃ y, 4 * R ^ 2 * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) < y ⬝ᵥ y} := by
      intro B hB
      by_cases h : B.det = 0
      · left; exact h
      · right; exact ⟨h, hB⟩
    calc gaussMat (m + 1) Bad ≤ gaussMat (m + 1) {B : RMat (m + 1) | B.det = 0} +
          gaussMat (m + 1) {B : RMat (m + 1) | B.det ≠ 0 ∧
            ∃ y, 4 * R ^ 2 * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) < y ⬝ᵥ y} :=
          (measure_mono hBsub).trans (measure_union_le _ _)
      _ ≤ 0 + ENNReal.ofReal ((1 + ((m + 1 : ℕ) : ℝ)) / R) := by
          rw [tl_det_null (m + 1)]; exact add_le_add le_rfl (tl_sigma R hR)
      _ ≤ ENNReal.ofReal (4 / ((m + 1 : ℕ) : ℝ) ^ 5) := by
          rw [zero_add]
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_div_iff₀ hR (by positivity), hRdef]
          have h5 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 5 := by positivity
          nlinarith
  have hF2 : gaussMat (m + 1) F ≤
      ENNReal.ofReal ((120 / (3 / 20) ^ 5) / ((m + 1 : ℕ) : ℝ) ^ 5) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((tl_frob (m + 1)).trans (tl_frob_bound (m + 1) (by omega)))
  have htot : gaussMat (m + 1) (goodSet (m + 1))ᶜ ≤
      ENNReal.ofReal ((120 / (3 / 20) ^ 5 + 4) / ((m + 1 : ℕ) : ℝ) ^ 5) := by
    calc gaussMat (m + 1) (goodSet (m + 1))ᶜ
        ≤ gaussMat (m + 1) F + gaussMat (m + 1) ((fun A : RMat (m + 1) => Aᵀ) ⁻¹' Bad) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((120 / (3 / 20) ^ 5) / ((m + 1 : ℕ) : ℝ) ^ 5) +
          ENNReal.ofReal (4 / ((m + 1 : ℕ) : ℝ) ^ 5) := by
          rw [hBadT]; exact add_le_add hF2 hBad2
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot
end QMatVecLB.CO2.TAIL
open QMatVecLB.CO2 QMatVecLB.CO2.TAIL in
theorem solution :
    (∀ n : ℕ, MeasurableSet (goodSet n)) ∧
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (gaussMat n (goodSet n)ᶜ).toReal ≤ C / (n : ℝ) ^ 5 := by
  refine ⟨tl_goodSet_meas, 120 / (3 / 20) ^ 5 + 4, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact tl_main m
end

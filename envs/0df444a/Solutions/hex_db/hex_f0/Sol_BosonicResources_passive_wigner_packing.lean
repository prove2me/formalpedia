-- Prove2me | solution 1 for BosonicResources.passive_wigner_packing
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T17:47:47.90399+00:00
-- url     : https://prove2.me/submissions/7bf9a000-25ed-41b1-a1a8-104d349c753e

import Mathlib
import Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density
import Definitions.hex_4a.hex_f7.Def_BosonicLearn_IsPassive
import Theorems.hex_0f.hex_fe.Thm_BosonicLearn_fugacity_isGaussianState
import Theorems.hex_03.hex_cb.Thm_BosonicLearn_gammaFock_basic
import Theorems.hex_54.hex_29.Thm_BosonicLearn_gammaFock_one_photon
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Theorems.hex_ff.hex_f1.Thm_BosonicResources_lemma_C1

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix
namespace GaussianLearningKL

/-- For positive real densities, the log-likelihood ratio is the pointwise difference of logs. -/
private theorem llr_eq_log_densities {X : Type*} [MeasurableSpace X]
    (P Q m : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite m]
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hpos : ∀ x, 0 < p x) (hqpos : ∀ x, 0 < q x)
    (hP : P = m.withDensity (fun x => ENNReal.ofReal (p x)))
    (hQ : Q = m.withDensity (fun x => ENNReal.ofReal (q x))) :
    P ≪ Q ∧ llr P Q =ᵐ[P] fun x => Real.log (p x) - Real.log (q x) := by
  have hPm : P ≪ m := hP ▸ withDensity_absolutelyContinuous _ _
  have hQm : Q ≪ m := hQ ▸ withDensity_absolutelyContinuous _ _
  have hmQ : m ≪ Q := by
    intro s hs
    rw [hQ, withDensity_apply_eq_zero hq.ennreal_ofReal] at hs
    have hfull : {x | ENNReal.ofReal (q x) ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall (fun x => ENNReal.ofReal_ne_zero_iff.mpr (hqpos x))
    simpa only [hfull, Set.univ_inter] using hs
  have hPQ : P ≪ Q := hPm.trans hmQ
  refine ⟨hPQ, ?_⟩
  have hpr : P.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (p x) := by
    rw [hP]
    exact Measure.rnDeriv_withDensity _ hp.ennreal_ofReal
  have hqr : Q.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (q x) := by
    rw [hQ]
    exact Measure.rnDeriv_withDensity _ hq.ennreal_ofReal
  filter_upwards [hPQ (Measure.rnDeriv_eq_div hPm hQm), hPm hpr, hPm hqr] with x hratio hp' hq'
  simp only [llr, hratio, hp', hq', ENNReal.toReal_div, ENNReal.toReal_ofReal (hpos x).le,
    ENNReal.toReal_ofReal (hqpos x).le, Real.log_div (hpos x).ne' (hqpos x).ne']

private def quad {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x)

private theorem quad_sum {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    quad A x = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The expected quadratic form of a centered Gaussian is the trace of the product with
its covariance, and the quadratic form is integrable. -/
theorem quadratic_moment {d : Type} [Fintype d] [DecidableEq d] (A S : Matrix d d ℝ)
    (hS : S.PosSemidef) :
    Integrable (quad A) (multivariateGaussian 0 S) ∧
    ∫ x, quad A x ∂(multivariateGaussian 0 S) = (A * S).trace := by
  let P := multivariateGaussian 0 S
  have hL (i : d) : MemLp (fun x : EuclideanSpace ℝ d => x i) 2 P :=
    by
      change MemLp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := d) i) ∘ id) 2 P
      exact ContinuousLinearMap.comp_memLp' _ IsGaussian.memLp_two_id
  have h0 (i : d) : ∫ x : EuclideanSpace ℝ d, x i ∂P = 0 := by
    have h := (EuclideanSpace.proj i).integral_comp_id_comm (μ := P) IsGaussian.integrable_id
    simpa [P] using h
  have hcov (i j : d) : ∫ x : EuclideanSpace ℝ d, x i * x j ∂P = S j i := by
    have h := covariance_eval_multivariateGaussian (μ := 0) hS i j
    rw [covariance_eq_sub (hL i) (hL j), h0, h0, zero_mul, sub_zero] at h
    exact h.trans (by simpa using hS.isHermitian.apply j i)
  have hprod (i j : d) : Integrable (fun x : EuclideanSpace ℝ d => A i j * (x i * x j)) P :=
    ((hL i).integrable_mul (hL j)).const_mul _
  have he : quad A = fun x => ∑ i, ∑ j, A i j * (x i * x j) := funext (quad_sum A)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j)), ?_⟩
  change (∫ x : EuclideanSpace ℝ d, ∑ i, ∑ j, A i j * (x i * x j) ∂P) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hprod _ j), integral_const_mul, hcov]
  rfl

private noncomputable def normalizer {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) : ℝ :=
  1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card d * S.det)

private noncomputable def pdf {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ)
    (x : EuclideanSpace ℝ d) : ℝ :=
  normalizer S * Real.exp (-(1 / 2) * quad S⁻¹ x)

private theorem normalizer_pos {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) (hS : S.PosDef) :
    0 < normalizer S := by
  unfold normalizer
  have hdet := hS.det_pos
  positivity

private theorem measurable_pdf {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) :
    Measurable (pdf S) := by
  unfold pdf
  simp_rw [quad_sum]
  fun_prop

private theorem density_eq {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) (hS : S.PosDef) :
    multivariateGaussian 0 S = volume.withDensity (fun x => ENNReal.ofReal (pdf S x)) := by
  simpa [pdf, normalizer, quad] using BosonicResources.multivariateGaussian_density 0 S hS

/-- Relative entropy of centered, nondegenerate Gaussians of equal covariance determinant. -/
theorem centered_kl_of_det_eq {d : Type} [Fintype d] [DecidableEq d] (S T : Matrix d d ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (hdet : S.det = T.det) :
    klDiv (multivariateGaussian 0 S) (multivariateGaussian 0 T) =
      ENNReal.ofReal (((T⁻¹ * S).trace - Fintype.card d) / 2) := by
  let P := multivariateGaussian 0 S
  let Q := multivariateGaussian 0 T
  have hsn := normalizer_pos S hS
  have htn := normalizer_pos T hT
  have hnorm : normalizer S = normalizer T := by simp only [normalizer, hdet]
  have hpositive (A : Matrix d d ℝ) (hA : A.PosDef) (x) : 0 < pdf A x :=
    mul_pos (normalizer_pos A hA) (Real.exp_pos _)
  obtain ⟨hac, hr⟩ := llr_eq_log_densities P Q volume _ _
    (measurable_pdf S) (measurable_pdf T) (hpositive S hS) (hpositive T hT)
    (density_eq S hS) (density_eq T hT)
  have hratio : llr P Q =ᵐ[P] fun x => (1/2 : ℝ) * (quad T⁻¹ x - quad S⁻¹ x) := by
    filter_upwards [hr] with x hx
    rw [hx]
    simp only [pdf, Real.log_mul htn.ne' (Real.exp_pos _).ne', hnorm, Real.log_exp]
    ring
  obtain ⟨hiT, heT⟩ := quadratic_moment T⁻¹ S hS.posSemidef
  obtain ⟨hiS, heS⟩ := quadratic_moment S⁻¹ S hS.posSemidef
  have hInt : Integrable (llr P Q) P := (((hiT.sub hiS).const_mul (1/2 : ℝ)).congr hratio.symm)
  change klDiv P Q = _
  rw [klDiv_of_ac_of_integrable hac hInt, integral_congr_ae hratio]
  change ENNReal.ofReal ((∫ x, (1/2 : ℝ) * (quad T⁻¹ x - quad S⁻¹ x) ∂P) + Q.real Set.univ - P.real Set.univ) = _
  rw [integral_const_mul, integral_sub hiT hiS, heT, heS, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Matrix.trace_one, probReal_univ, probReal_univ]
  congr 1
  ring

end GaussianLearningKL

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix
namespace GaussianLearningKL

variable {d r : Type} [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]

private def proj (U : Matrix d r ℝ) : Matrix d d ℝ := U * Uᵀ

/-- An isotropic covariance with a relative perturbation on the column space of U. -/
def spike (a t : ℝ) (U : Matrix d r ℝ) : Matrix d d ℝ := a • (1 + t • proj U)

omit [DecidableEq d] in
private theorem proj_sq (U : Matrix d r ℝ) (hU : Uᵀ * U = 1) : proj U * proj U = proj U := by
  dsimp [proj]
  rw [Matrix.mul_assoc U Uᵀ (U * Uᵀ), ← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul]

omit [DecidableEq d] in
private theorem proj_trace (U : Matrix d r ℝ) (hU : Uᵀ * U = 1) :
    (proj U).trace = Fintype.card r := by
  rw [proj, Matrix.trace_mul_comm, hU, Matrix.trace_one]

omit [DecidableEq d] [DecidableEq r] in
private theorem proj_psd (U : Matrix d r ℝ) : (proj U).PosSemidef := by
  simpa only [proj, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose U

omit [DecidableEq d] [DecidableEq r] in
private theorem trace_cross_nonneg (U V : Matrix d r ℝ) : 0 ≤ (proj V * proj U).trace := by
  have h : (proj V * proj U).trace = ((Vᵀ * U)ᵀ * (Vᵀ * U)).trace := by
    dsimp [proj]
    rw [← Matrix.mul_assoc _ U Uᵀ, Matrix.trace_mul_comm _ Uᵀ, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [h]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self (Vᵀ * U)).trace_nonneg

omit [DecidableEq r] in
theorem spike_posDef {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (U : Matrix d r ℝ) :
    (spike a t U).PosDef :=
  (Matrix.PosDef.one.add_posSemidef ((proj_psd U).smul ht)).smul ha

private theorem spike_det_eq (a t : ℝ) (U V : Matrix d r ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (spike a t U).det = (spike a t V).det := by
  simp only [spike, Matrix.det_smul]
  congr 1
  unfold proj
  rw [← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul, hU,
      ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul, hV]

private theorem spike_inv (a t : ℝ) (ha : a ≠ 0) (ht : 1+t ≠ 0)
    (V : Matrix d r ℝ) (hV : Vᵀ * V = 1) :
    (spike a t V)⁻¹ = a⁻¹ • (1 - (t/(1+t)) • proj V) := by
  apply Matrix.inv_eq_left_inv
  dsimp only [spike]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul,
    sub_mul, one_mul, mul_add, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    proj_sq V hV]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The excess trace of the relative covariance of two equal-rank perturbations. -/
theorem spike_relative_trace (a t : ℝ) (ha : a ≠ 0) (ht : 1+t ≠ 0) (U V : Matrix d r ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ((spike a t V)⁻¹ * spike a t U).trace - Fintype.card d =
      t^2 / (1+t) * ((Fintype.card r : ℝ) - (proj V * proj U).trace) := by
  rw [spike_inv a t ha ht V hV]
  unfold spike
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul,
    sub_mul, one_mul, mul_add, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    proj_trace U hU, proj_trace V hV]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem spike_relative_trace_le (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (U V : Matrix d r ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ((spike a t V)⁻¹ * spike a t U).trace - Fintype.card d ≤ (Fintype.card r : ℝ) * t^2 := by
  rw [spike_relative_trace a t ha.ne' (by positivity) U V hU hV]
  have hcross := trace_cross_nonneg U V
  calc
    _ ≤ t^2 / (1+t) * (Fintype.card r : ℝ) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hcross) (by positivity)
    _ ≤ t^2 * (Fintype.card r : ℝ) := by
      gcongr
      exact div_le_self (sq_nonneg _) (by linarith)
    _ = _ := mul_comm _ _

private def blocks (A B : Matrix d d ℝ) : Matrix (d ⊕ d) (d ⊕ d) ℝ := Matrix.fromBlocks A 0 0 B

private theorem blocks_posDef (A B : Matrix d d ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    (blocks A B).PosDef := by
  let _ := hA.isUnit.invertible
  have h : (blocks A B).PosSemidef := by
    have h' := (Matrix.PosDef.fromBlocks₁₁ (0 : Matrix d d ℝ) B hA).mpr (by simpa using hB.posSemidef)
    simpa only [blocks, Matrix.conjTranspose_zero] using h'
  apply h.posDef_iff_det_ne_zero.mpr
  rw [blocks, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hA.det_pos.ne' hB.det_pos.ne'

private theorem blocks_inv (A B : Matrix d d ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    (blocks A B)⁻¹ = blocks A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  simp only [blocks, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.fromBlocks_one]

private theorem blocks_mul (A B C D : Matrix d d ℝ) :
    blocks A B * blocks C D = blocks (A*C) (B*D) := by
  simp [blocks, Matrix.fromBlocks_multiply]

omit [DecidableEq d] in
private theorem blocks_trace (A B : Matrix d d ℝ) : (blocks A B).trace = A.trace + B.trace := by
  simp [blocks, Matrix.trace, Fintype.sum_sum_type]

/-- Gaussian KL bound for two equal-rank spiked covariance blocks, with independent
isotropic scales and independently tunable relative spike sizes on the two blocks. -/
theorem two_block_spikes_kl_le (a b t z : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (U V : Matrix d r ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    klDiv (multivariateGaussian 0 (Matrix.fromBlocks (spike a t U) 0 0 (spike b z U)))
          (multivariateGaussian 0 (Matrix.fromBlocks (spike a t V) 0 0 (spike b z V))) ≤
      ENNReal.ofReal ((Fintype.card r : ℝ) * (t^2 + z^2) / 2) := by
  let S (W : Matrix d r ℝ) := blocks (spike a t W) (spike b z W)
  have hpd (W : Matrix d r ℝ) : (S W).PosDef := blocks_posDef _ _ (spike_posDef ha ht W) (spike_posDef hb hz W)
  have hd : (S U).det = (S V).det := by
    simp only [S, blocks, Matrix.det_fromBlocks_zero₂₁, spike_det_eq a t U V hU hV, spike_det_eq b z U V hU hV]
  change klDiv (multivariateGaussian 0 (S U)) (multivariateGaussian 0 (S V)) ≤ _
  rw [centered_kl_of_det_eq _ _ (hpd U) (hpd V) hd]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [S]
  rw [blocks_inv _ _ (spike_posDef ha ht V) (spike_posDef hb hz V), blocks_mul, blocks_trace]
  simp only [Fintype.card_sum, Nat.cast_add]
  nlinarith only [spike_relative_trace_le a t ha ht U V hU hV,
    spike_relative_trace_le b z hb hz U V hU hV]

omit [Fintype d] [DecidableEq r] in
/-- Writing the same scaled spike on both diagonal blocks. -/
private theorem passive_block_repr (a t : ℝ) (U : Matrix d r ℝ) :
    a • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) + (a*t) • Matrix.fromBlocks (U * Uᵀ) 0 0 (U * Uᵀ) =
      Matrix.fromBlocks (spike a t U) 0 0 (spike a t U) := by
  rw [← Matrix.fromBlocks_one (l := d) (m := d)]
  simp only [Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_add, add_zero, spike, proj, smul_add, smul_smul]

/-- Gaussian Wigner observations on the finite projector packing used in Theorem S3. -/
theorem passive_packing_kl_le {n : ℕ} (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε)
    (U V : Matrix (Fin n) (Fin ⌈(n : ℝ)/9⌉₊) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    klDiv (multivariateGaussian 0
        ((1/2 : ℝ) • 1 + (90*ε/n) • Matrix.fromBlocks (U*Uᵀ) 0 0 (U*Uᵀ)))
      (multivariateGaussian 0
        ((1/2 : ℝ) • 1 + (90*ε/n) • Matrix.fromBlocks (V*Vᵀ) 0 0 (V*Vᵀ))) ≤
      ENNReal.ofReal (32400*ε^2/n) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  let t : ℝ := 180*ε/n
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hscale : (1/2 : ℝ)*t = 90*ε/n := by dsimp [t]; ring
  rw [← hscale, passive_block_repr, passive_block_repr]
  refine (two_block_spikes_kl_le (1/2) (1/2) t t (by norm_num) (by norm_num) ht ht U V hU hV).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Fintype.card_fin]
  have hr : (⌈(n : ℝ)/9⌉₊ : ℝ) ≤ n := by
    exact_mod_cast (Nat.ceil_le.mpr (by linarith : (n : ℝ)/9 ≤ n))
  calc
    _ ≤ (n : ℝ) * (t^2 + t^2) / 2 := by gcongr
    _ = _ := by dsimp [t]; field_simp; ring

end GaussianLearningKL

open Matrix BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix ComplexOrder

namespace PassiveWigner
noncomputable section

def cx {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) : Matrix (Fin n) (Fin s) ℂ :=
  U.map Complex.ofRealHom

lemma cx_mul {n s k : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (V : Matrix (Fin s) (Fin k) ℝ) :
    cx (U * V) = cx U * cx V := by
  ext i j
  simp [cx, Matrix.mul_apply]

lemma cx_transpose {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) :
    cx Uᵀ = (cx U)ᴴ := by
  ext i j
  simp [cx, Matrix.conjTranspose_apply]

lemma cx_one {n : ℕ} : cx (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [cx, Matrix.one_apply, h]

lemma cx_frame {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) :
    (cx U)ᴴ * cx U = 1 := by rw [← cx_transpose, ← cx_mul, hU, cx_one]

def projector {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) := U * Uᵀ
def cprojector {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) := cx (projector U)
def fugacity {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (r : ℝ) := (r : ℂ) • cprojector U

lemma cprojector_apply {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) :
    cprojector U = cx U * (cx U)ᴴ := by rw [cprojector, projector, cx_mul, cx_transpose]

lemma cprojector_mul {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) :
    cprojector U * cprojector U = cprojector U := by
  rw [cprojector_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (cx U)ᴴ, cx_frame _ hU, Matrix.one_mul]

lemma cprojector_psd {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) :
    (cprojector U).PosSemidef := by
  rw [cprojector_apply]
  exact Matrix.posSemidef_self_mul_conjTranspose _

lemma compl_cprojector_psd {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) :
    (1 - cprojector U).PosSemidef := by
  let P := cprojector U
  have hp : Pᴴ = P := (cprojector_psd U).isHermitian
  have hpp : P * P = P := cprojector_mul U hU
  have h := Matrix.posSemidef_self_mul_conjTranspose (1 - P)
  simpa [Matrix.conjTranspose_sub, hp, sub_mul, mul_sub, hpp] using h

lemma fugacity_psd {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (fugacity U r).PosSemidef := (cprojector_psd U).smul (Complex.zero_le_real.mpr hr)

lemma fugacity_lt_one {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) : (1 - fugacity U r).PosDef := by
  have e : 1 - fugacity U r = ((1 - r : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
      (r : ℂ) • (1 - cprojector U) := by
    unfold fugacity
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  rw [e]
  exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (sub_pos.mpr hr1))).add_posSemidef
    ((compl_cprojector_psd U hU).smul (Complex.zero_le_real.mpr hr))

lemma fugacity_det {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) (r : ℝ) :
    (1 - fugacity U r).det = (((1 - r) ^ s : ℝ) : ℂ) := by
  rw [fugacity, cprojector_apply, ← Matrix.smul_mul, Matrix.det_one_sub_mul_comm,
    Matrix.mul_smul, cx_frame _ hU]
  have e : (1 : Matrix (Fin s) (Fin s) ℂ) - (r : ℂ) • 1 = (1 - (r : ℂ)) • 1 := by rw [sub_smul, one_smul]
  rw [e]
  simp

lemma cayley {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (1 + fugacity U (t / (1 + t))) * (1 - fugacity U (t / (1 + t)))⁻¹ =
        1 + ((2 * t : ℝ) : ℂ) • cprojector U := by
  let P := cprojector U
  let r : ℂ := ((t / (1+t) : ℝ) : ℂ)
  have hP : P * P = P := cprojector_mul U hU
  have he : r + r * (t : ℂ) = t := by
    dsimp [r]
    push_cast
    field_simp
  have hinv : (1 - r • P)⁻¹ = 1 + (t : ℂ) • P := by
    apply Matrix.inv_eq_right_inv
    rw [sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, hP,
      smul_smul, ← add_smul, he, add_sub_cancel_right]
  change (1 + r • P) * (1 - r • P)⁻¹ = _
  rw [hinv, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, hP,
    smul_smul, ← add_smul, he, add_assoc, ← add_smul]
  push_cast
  rw [two_mul]

def covariance {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (t : ℝ) :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) +
    t • Matrix.fromBlocks (projector U) 0 0 (projector U)

lemma passive_state {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ ρ : State (Occupation (Fin n)), ρ.coefficients = fugacityCoeff (fugacity U (t/(1+t))) ∧
      IsPassive ρ ∧ IsGaussianState ρ 0 (covariance U t) := by
  have hpos : 0 < 1+t := by linarith
  have hr : 0 ≤ t/(1+t) := div_nonneg ht hpos.le
  have hr1 : t/(1+t) < 1 := (div_lt_one hpos).mpr (by linarith)
  obtain ⟨ρ, hρ, hG⟩ := fugacity_isGaussianState _ (fugacity_psd U hr) (fugacity_lt_one U hU hr hr1)
  rw [cayley U hU t ht] at hG
  have hcov : (1 / 2 : ℝ) • Matrix.fromBlocks
      ((1 + ((2 * t : ℝ) : ℂ) • cprojector U).map Complex.re)
      (-((1 + ((2 * t : ℝ) : ℂ) • cprojector U).map Complex.im))
      ((1 + ((2 * t : ℝ) : ℂ) • cprojector U).map Complex.im)
      ((1 + ((2 * t : ℝ) : ℂ) • cprojector U).map Complex.re) = covariance U t := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> by_cases hij : i = j <;>
      simp [covariance, cprojector, cx, hij, Complex.add_re, Complex.mul_re] <;> ring
  rw [hcov] at hG
  refine ⟨ρ, hρ, ⟨⟨0, _, hG⟩, ?_⟩, hG⟩
  intro u v huv
  rw [hρ]
  simp [fugacityCoeff, (gammaFock_basic _ u v).1 huv]

end
end PassiveWigner

open Matrix MeasureTheory
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion traceSize)
open scoped ENNReal Matrix

namespace PassiveWigner
noncomputable section

private lemma dot_as_inner {n : ℕ} (v w : Fin n → ℂ) :
    inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n)) (WithLp.toLp 2 w) = star v ⬝ᵥ w := by
  simp [PiLp.inner_apply, dotProduct, RCLike.inner_apply, mul_comm]

private lemma euclidean_unitary_norm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : Tᴴ * T = 1)
    (v : Fin n → ℂ) :
    ‖(WithLp.toLp 2 (T *ᵥ v) : EuclideanSpace ℂ (Fin n))‖ = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ := by
  have h : star (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hT, Matrix.vecMul_one]
  calc
    ‖(WithLp.toLp 2 (T *ᵥ v) : EuclideanSpace ℂ (Fin n))‖ = _ :=
      @norm_eq_sqrt_re_inner ℂ _ _ _ _ _
    _ = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ := by
      rw [@norm_eq_sqrt_re_inner ℂ _ _ _ _ (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))]
      rw [dot_as_inner, dot_as_inner, h]

private lemma restriction_norm_le {I : Type} {n : ℕ} (φ : Fin n ↪ I) (L : Hilbert I) :
    ‖(WithLp.toLp 2 (fun i => L (φ i)) : EuclideanSpace ℂ (Fin n))‖ ≤ ‖L‖ := by
  classical
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) L (Finset.univ.map φ)
  have hs : ∑ i, ‖L (φ i)‖ ^ 2 ≤ ‖L‖ ^ 2 := by simpa using h
  rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (fun i => L (φ i)) : EuclideanSpace ℂ (Fin n))] at hs
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => L (φ i)) : EuclideanSpace ℂ (Fin n)), norm_nonneg L]

/-- Testing the restriction of an infinite matrix to a finite coordinate subspace
against a unitary is bounded by its nuclear norm. -/
lemma test_block {I : Type} {n : ℕ} (φ : Fin n ↪ I) (X : Matrix I I ℂ)
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : Tᴴ * T = 1) :
    ENNReal.ofReal ‖(T * X.submatrix φ φ).trace‖ ≤ traceSize X := by
  classical
  apply le_iInf
  intro e
  apply ENNReal.ofReal_le_ofReal
  let l (k : ℕ) (i : Fin n) := e.left k (φ i)
  let r (k : ℕ) (i : Fin n) := e.right k (φ i)
  let f (k : ℕ) := star (r k) ⬝ᵥ (T *ᵥ l k)
  have hb (k : ℕ) : ‖f k‖ ≤ ‖e.left k‖ * ‖e.right k‖ := by
    dsimp only [f]
    rw [← dot_as_inner]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [euclidean_unitary_norm T hT, mul_comm]
    exact mul_le_mul (restriction_norm_le φ _) (restriction_norm_le φ _) (norm_nonneg _) (norm_nonneg _)
  have hX (i j : Fin n) : HasSum (fun k => l k j * star (r k i)) (X (φ j) (φ i)) := by
    have hs : Summable (fun k => l k j * star (r k i)) := by
      refine Summable.of_norm_bounded e.summable fun k => ?_
      rw [norm_mul, norm_star]
      exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _) (lp.norm_apply_le_norm (by norm_num) _ _)
        (norm_nonneg _) (norm_nonneg _)
    simpa only [e.coefficients] using hs.hasSum
  have hs : HasSum f (T * X.submatrix φ φ).trace := by
    have h : HasSum (fun k => ∑ i, ∑ j, T i j * (l k j * star (r k i))) (T * X.submatrix φ φ).trace :=
      hasSum_sum fun i _ => hasSum_sum fun j _ => (hX i j).mul_left _
    refine h.congr_fun fun k => ?_
    dsimp only [f, dotProduct, Matrix.mulVec, Pi.star_apply]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← hs.tsum_eq]
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb e.summable)).trans
    (Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb e.summable) e.summable)

end
end PassiveWigner

open Matrix BosonicLearn
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix ComplexOrder

namespace PassiveWigner
noncomputable section

lemma covariance_le_one {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) : (1 - covariance U t).PosSemidef := by
  let P := projector U
  let D := Matrix.fromBlocks P 0 0 P
  have hP : Pᵀ = P := by simp [P, projector, Matrix.transpose_mul]
  have hPP : P * P = P := by
    dsimp [P, projector]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have hD : Dᴴ = D := by simp [D, Matrix.fromBlocks_transpose, hP]
  have hDD : D * D = D := by simp [D, Matrix.fromBlocks_multiply, hPP]
  have hcomp : (1 - D).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - D)
    simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hD, mul_sub, sub_mul,
      Matrix.mul_one, Matrix.one_mul, hDD, sub_self, sub_zero] using h
  have heq : 1 - covariance U t =
      (1/2 - t) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) + t • (1 - D) := by
    change (1 : Matrix _ _ ℝ) - ((1/2 : ℝ) • 1 + t • D) = _
    rw [sub_smul, smul_sub]
    module
  rw [heq]
  exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht')).add (hcomp.smul ht)

lemma gramCrossTrace {n s : ℕ} (U V : Matrix (Fin n) (Fin s) ℝ) :
    ((projector U) * (projector V)).trace = ((Uᵀ * V) * (Uᵀ * V)ᵀ).trace := by
  unfold projector
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have e := Matrix.trace_mul_comm U (Uᵀ * (V * Vᵀ))
  rw [Matrix.mul_assoc, e]
  simp only [Matrix.mul_assoc]

lemma one_photon_test_trace {n s : ℕ} (U V : Matrix (Fin n) (Fin s) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (a : ℝ) :
    (((2 : ℂ) • cprojector U - 1) * ((a : ℂ) • (cprojector U - cprojector V))).trace =
      ((2 * a * (s - ((Uᵀ * V) * (Uᵀ * V)ᵀ).trace) : ℝ) : ℂ) := by
  have htr (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) :
     (cprojector U).trace = (s : ℂ) := by
    rw [cprojector_apply, Matrix.trace_mul_comm, cx_frame U hU, Matrix.trace_one, Fintype.card_fin]
  have hcross : (cprojector U * cprojector V).trace = (((Uᵀ * V) * (Uᵀ * V)ᵀ).trace : ℂ) := by
    rw [← gramCrossTrace, cprojector, cprojector, ← cx_mul]
    change (∑ i, ((projector U * projector V) i i : ℂ)) = (((projector U * projector V).trace : ℝ) : ℂ)
    simp [Matrix.trace]
  rw [Matrix.mul_smul, Matrix.trace_smul, sub_mul, Matrix.one_mul, Matrix.smul_mul, mul_sub,
    cprojector_mul U hU, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sub,
    htr U hU, htr V hV, hcross]
  push_cast
  simp only [smul_eq_mul]
  ring

lemma reflection_unitary {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) :
    ((2 : ℂ) • cprojector U - 1)ᴴ * ((2 : ℂ) • cprojector U - 1) = 1 := by
  have hH : (cprojector U)ᴴ = cprojector U := (cprojector_psd U).isHermitian
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hH, star_ofNat, Matrix.conjTranspose_one,
    sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    cprojector_mul U hU, smul_smul]
  module

def onePhoton {n : ℕ} : Fin n ↪ Occupation (Fin n) where
  toFun i := Pi.single i 1
  inj' := by
    intro i j h
    by_contra hne
    have e := congrFun h i
    simp [hne] at e

lemma onePhotonBlock {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) (r : ℝ) :
    (fugacityCoeff (fugacity U r)).submatrix onePhoton onePhoton =
      (((1 - r)^s * r : ℝ) : ℂ) • cprojector U := by
  ext i j
  change (1 - fugacity U r).det * gammaFock (fugacity U r) (Pi.single i 1) (Pi.single j 1) = _
  rw [(gammaFock_one_photon _ i j).2, fugacity_det U hU r]
  simp [fugacity, mul_assoc]

end
end PassiveWigner

namespace PassiveWigner
/-- The S52 ensemble scaled to accuracy ε; all constants are uniform in the mode count. -/
lemma numbers (n : ℕ) (hn : 100 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/36) :
    let s := ⌈(n : ℝ) / 9⌉₊
    let t := 90 * ε / n
    let r := t / (1+t)
    0 < t ∧ t ≤ 1 / 4 ∧ 0 < r ∧ 2 * ε < (1-r)^s * r * ((s : ℝ) - n / 18) := by
  dsimp only
  let s := ⌈(n : ℝ) / 9⌉₊
  let t := 90 * ε / n
  let r := t / (1+t)
  change 0 < t ∧ t ≤ 1/4 ∧ 0 < r ∧ 2 * ε < (1-r)^s * r * ((s:ℝ) - n/18)
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have ht : 0 < t := div_pos (by positivity) hnpos
  have htn : t * n = 90 * ε := div_mul_cancel₀ _ hnpos.ne'
  have ht' : t ≤ 1/4 := (div_le_iff₀ hnpos).mpr (by linarith)
  have h1t : 0 < 1 + t := by linarith
  have hr : 0 < r := div_pos ht h1t
  have hr' : r ≤ t := (div_le_iff₀ h1t).mpr (by nlinarith [sq_nonneg t])
  have hrlo : 4/5 * t ≤ r := (le_div_iff₀ h1t).mpr (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')])
  have hslo : (n : ℝ) / 9 ≤ s := Nat.le_ceil _
  have hshi : (s : ℝ) ≤ 2/15 * n := by
    have h := Nat.ceil_lt_add_one (div_nonneg hnpos.le (by norm_num : (0:ℝ) ≤ 9))
    dsimp only [s]
    linarith
  have hsr : (s:ℝ) * r ≤ 1/3 := by
    calc
      (s:ℝ) * r ≤ (s:ℝ) * t := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)
      _ ≤ (2/15*n)*t := mul_le_mul_of_nonneg_right hshi ht.le
      _ ≤ 1/3 := by nlinarith
  have hd : 2/3 ≤ (1-r)^s := by
    have hh := one_add_mul_le_pow (show -2 ≤ -r by linarith) s
    rw [← sub_eq_add_neg] at hh
    nlinarith
  refine ⟨ht, ht', hr, ?_⟩
  have hgap : (n:ℝ)/18 ≤ (s:ℝ) - n/18 := by linarith
  have hprod := mul_le_mul hd hrlo (by positivity : 0 ≤ 4/5*t) (by positivity : 0 ≤ (1-r)^s)
  have hfinal := mul_le_mul hprod hgap (by positivity : 0 ≤ (n:ℝ)/18) (by positivity : 0 ≤ (1-r)^s*r)
  nlinarith
end PassiveWigner

open Matrix BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix ENNReal

namespace PassiveWigner
noncomputable section

/-- The single-photon test 2UU†−I already separates the Appendix C.1 ensemble. -/
lemma quantumPacking {n M : ℕ} (hn : 100 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 36)
    (U : Fin M → Matrix (Fin n) (Fin ⌈(n : ℝ)/9⌉₊) ℝ)
    (hU : ∀ a, (U a)ᵀ * U a = 1)
    (hsep : ∀ a b, a ≠ b → (((U a)ᵀ * U b) * ((U a)ᵀ * U b)ᵀ).trace ≤ (n : ℝ)/18) :
    ∃ ρ : Fin M → State (Occupation (Fin n)),
      (∀ a, IsPassive (ρ a) ∧ IsGaussianState (ρ a) 0 (covariance (U a) (90*ε/n)) ∧
        (1 - covariance (U a) (90*ε/n)).PosSemidef) ∧
      ∀ a b, a ≠ b → ENNReal.ofReal ε + ENNReal.ofReal ε <
          traceDist (ρ a).coefficients (ρ b).coefficients := by
  classical
  let s := ⌈(n : ℝ)/9⌉₊
  let t := 90 * ε/n
  let r := t/(1+t)
  let c := (1-r)^s*r
  obtain ⟨ht, ht', hr, hc⟩ := numbers n hn ε hε hε'
  change 0 < t at ht
  change t ≤ 1 / 4 at ht'
  change 0 < r at hr
  change 2 * ε < c * ((s:ℝ) - n/18) at hc
  have hr1 : r < 1 := (div_lt_one (by linarith : 0 < 1+t)).mpr (by linarith)
  have hc0 : 0 ≤ c := mul_nonneg (pow_nonneg (sub_nonneg.mpr hr1.le) _) hr.le
  choose ρ hcoef hp hG using fun a => passive_state (U a) (hU a) t ht.le
  refine ⟨ρ, fun a => ⟨hp a, hG a, covariance_le_one (U a) (hU a) t ht.le (by linarith)⟩, ?_⟩
  intro a b hab
  let X := (ρ a).coefficients - (ρ b).coefficients
  let T := (2 : ℂ) • cprojector (U a) - 1
  have hblock : X.submatrix onePhoton onePhoton = (c : ℂ) • (cprojector (U a) - cprojector (U b)) := by
    change ((ρ a).coefficients - (ρ b).coefficients).submatrix onePhoton onePhoton = _
    change (ρ a).coefficients.submatrix onePhoton onePhoton - (ρ b).coefficients.submatrix onePhoton onePhoton = _
    rw [hcoef a, hcoef b, onePhotonBlock _ (hU a), onePhotonBlock _ (hU b), smul_sub]
  have htrace := test_block onePhoton X T (reflection_unitary _ (hU a))
  rw [hblock, one_photon_test_trace _ _ (hU a) (hU b) c, Complex.norm_real, Real.norm_eq_abs] at htrace
  have hgap := mul_le_mul_of_nonneg_left (sub_le_sub_left (hsep a b hab) (s:ℝ)) hc0
  have hl : 4*ε < |2*c*((s:ℝ) - (((U a)ᵀ * U b) * ((U a)ᵀ * U b)ᵀ).trace)| := by
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  change ENNReal.ofReal ε + ENNReal.ofReal ε < _ / 2
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have he : (ENNReal.ofReal ε + ENNReal.ofReal ε) * 2 = ENNReal.ofReal (4*ε) := by
    rw [← ENNReal.ofReal_add hε.le hε.le, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [he]
  exact ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hl)).mpr hl).trans_le htrace

end
end PassiveWigner

open Matrix
open scoped Matrix

namespace PassiveWigner
/-- Convert the exponential packing in C.1 into a logarithmic lower bound with at least eight labels. -/
lemma countFamily :
    ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      100 ≤ n ∧ ∃ M : ℕ, 8 ≤ M ∧ A*(n:ℝ)^2 ≤ Real.log M ∧
        ∃ U : Fin M → Matrix (Fin n) (Fin ⌈(n:ℝ)/9⌉₊) ℝ,
          (∀ a, (U a)ᵀ * U a = 1) ∧
          ∀ a b, a ≠ b → (((U a)ᵀ * U b) * ((U a)ᵀ * U b)ᵀ).trace ≤ (n:ℝ)/18 := by
  obtain ⟨c, hc, hC⟩ := BosonicResources.lemma_C1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c*Real.log 2, by positivity, max 100 ⌈3/c⌉₊, ?_⟩
  intro n hn
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hnc : ⌈3/c⌉₊ ≤ n := (le_max_right _ _).trans hn
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnc' : 3/c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnc)
  have hnc3 := (div_le_iff₀ hc).mp hnc'
  have hcn : 3 ≤ c*(n:ℝ)^2 := by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hc.le hn0) (sub_nonneg.mpr hnr)]
  obtain ⟨M, hM, U, hU, hO⟩ := hC n (by omega)
  have h8r : (8:ℝ) ≤ M := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hcn
    norm_num at h
    exact h.trans hM
  have hlogM := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _) hM
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at hlogM
  exact ⟨hn100, M, by exact_mod_cast h8r, by linarith, U, hU, hO⟩
end PassiveWigner

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn MeasureTheory ProbabilityTheory InformationTheory
open scoped Matrix ENNReal

theorem solution :
    ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 36 →
        ∃ M : ℕ, 8 ≤ M ∧ A * (n : ℝ) ^ 2 ≤ Real.log M ∧
          ∃ (ρ : Fin M → State (Occupation (Fin n)))
            (S : Fin M → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
            (∀ a, IsPassive (ρ a) ∧ IsGaussianState (ρ a) 0 (S a) ∧
              ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S a).PosSemidef) ∧
            (∀ a b, a ≠ b → ENNReal.ofReal ε + ENNReal.ofReal ε <
              traceDist (ρ a).coefficients (ρ b).coefficients) ∧
            ∀ a b, klDiv (multivariateGaussian 0 (S a)) (multivariateGaussian 0 (S b)) ≤
              ENNReal.ofReal (B * ε ^ 2 / n) := by
  obtain ⟨A, hA, n₀, hfamily⟩ := PassiveWigner.countFamily
  refine ⟨A, hA, 32400, by norm_num, n₀, ?_⟩
  intro n hn ε hε hεmax
  obtain ⟨hn100, M, hM, hsize, U, hU, hO⟩ := hfamily n hn
  obtain ⟨ρ, hs, hsep⟩ := PassiveWigner.quantumPacking hn100 ε hε hεmax U hU hO
  refine ⟨M, hM, hsize, ρ, fun a => PassiveWigner.covariance (U a) (90 * ε/n),
    hs, hsep, fun a b => ?_⟩
  exact GaussianLearningKL.passive_packing_kl_le (by omega) ε hε.le (U a) (U b) (hU a) (hU b)

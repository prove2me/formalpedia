-- Prove2me | solution 1 for QLSSimOpt.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:34:05.449612+00:00
-- url     : https://prove2.me/submissions/e89c5c30-6d82-499b-9375-d1f321fc9874

import Mathlib
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

open QLSSimOpt

namespace L42

section act
variable {γ : Type*} [Fintype γ]

lemma act_eq [DecidableEq γ] (A : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act A v = Matrix.toEuclideanLin A v := rfl

lemma act_add_vec (A : Matrix γ γ ℂ) (v w : EuclideanSpace ℂ γ) :
    act A (v + w) = act A v + act A w := by
  simp [act, Matrix.mulVec_add]

lemma act_sub_vec (A : Matrix γ γ ℂ) (v w : EuclideanSpace ℂ γ) :
    act A (v - w) = act A v - act A w := by
  simp [act, Matrix.mulVec_sub]

lemma act_smul_vec (A : Matrix γ γ ℂ) (c : ℂ) (v : EuclideanSpace ℂ γ) :
    act A (c • v) = c • act A v := by
  simp [act, Matrix.mulVec_smul]

lemma act_zero_vec (A : Matrix γ γ ℂ) : act A (0 : EuclideanSpace ℂ γ) = 0 := by
  simp [act]

lemma act_mul (A B : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (A * B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

lemma act_add_mat (A B : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (A + B) v = act A v + act B v := by
  simp [act, Matrix.add_mulVec]

lemma act_sub_mat (A B : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (A - B) v = act A v - act B v := by
  simp [act, Matrix.sub_mulVec]

lemma act_smul_mat (c : ℂ) (A : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (c • A) v = c • act A v := by
  simp [act, Matrix.smul_mulVec]

lemma act_one [DecidableEq γ] (v : EuclideanSpace ℂ γ) : act (1 : Matrix γ γ ℂ) v = v := by
  simp [act]

lemma act_herm [DecidableEq γ] (P : Matrix γ γ ℂ) (hP : P.IsHermitian)
    (x y : EuclideanSpace ℂ γ) :
    inner ℂ (act P x) y = inner ℂ x (act P y) := by
  have := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP) x y
  simpa [act_eq] using this

lemma act_norm_le [DecidableEq γ] (A : Matrix γ γ ℂ) (x : EuclideanSpace ℂ γ) :
    ‖act A x‖ ≤ specNorm A * ‖x‖ :=
  Matrix.l2_opNorm_mulVec A x

lemma act_kerProj [DecidableEq γ] (M : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (kerProj M) v = (LinearMap.ker (Matrix.toEuclideanLin M)).starProjection v := by
  conv_rhs => rw [← (EuclideanSpace.basisFun γ ℂ).sum_repr v]
  rw [map_sum]
  ext i
  simp only [act, kerProj, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul]
  rw [WithLp.ofLp_sum]
  simp [mul_comm]

lemma pinvHerm_mul_mul [DecidableEq γ] (N : Matrix γ γ ℂ) (hN : N.IsHermitian) :
    pinvHerm hN * N * N = N := by
  have hspec := hN.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix γ γ ℂ := (hN.eigenvectorUnitary : Matrix γ γ ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hN.eigenvectorUnitary
  unfold pinvHerm
  rw [← hU]
  calc U * diagonal (fun i => (((hN.eigenvalues i)⁻¹ : ℝ) : ℂ)) * star U * N * N
      = U * diagonal (fun i => (((hN.eigenvalues i)⁻¹ : ℝ) : ℂ)) * star U *
          (U * diagonal (RCLike.ofReal ∘ hN.eigenvalues) * star U) *
          (U * diagonal (RCLike.ofReal ∘ hN.eigenvalues) * star U) := by
        rw [← hspec]
    _ = U * (diagonal (fun i => (((hN.eigenvalues i)⁻¹ : ℝ) : ℂ)) * (star U * U) *
          diagonal (RCLike.ofReal ∘ hN.eigenvalues) * (star U * U) *
          diagonal (RCLike.ofReal ∘ hN.eigenvalues)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (RCLike.ofReal ∘ hN.eigenvalues) * star U := by
        rw [hUU, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 2
        congr 1
        funext i
        simp only [Function.comp_apply]
        by_cases h : hN.eigenvalues i = 0
        · simp [h]
        · have : ((hN.eigenvalues i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
          push_cast
          field_simp
          rw [sq]
          rfl
    _ = N := hspec.symm

end act

section vec4
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `G`-component `g` of a vector on `GD`. -/
noncomputable def comp (g : Fin 4) (w : EuclideanSpace ℂ (Fin 4 × ι)) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => w (g, i))

lemma vec4_apply (v0 v1 v2 v3 : EuclideanSpace ℂ ι) (g : Fin 4) (i : ι) :
    vec4 v0 v1 v2 v3 (g, i) = ![v0, v1, v2, v3] g i := rfl

lemma vec4_eta (w : EuclideanSpace ℂ (Fin 4 × ι)) :
    w = vec4 (comp 0 w) (comp 1 w) (comp 2 w) (comp 3 w) := by
  ext ⟨g, i⟩
  fin_cases g <;> rfl

lemma inner_vec4 (a0 a1 a2 a3 b0 b1 b2 b3 : EuclideanSpace ℂ ι) :
    inner ℂ (vec4 a0 a1 a2 a3) (vec4 b0 b1 b2 b3) =
      inner ℂ a0 b0 + inner ℂ a1 b1 + inner ℂ a2 b2 + inner ℂ a3 b3 := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_four, vec4_apply]
  simp [Finset.sum_add_distrib]

lemma norm_vec4_sq (a0 a1 a2 a3 : EuclideanSpace ℂ ι) :
    ‖vec4 a0 a1 a2 a3‖ ^ 2 = ‖a0‖ ^ 2 + ‖a1‖ ^ 2 + ‖a2‖ ^ 2 + ‖a3‖ ^ 2 := by
  have h := congrArg Complex.re (inner_vec4 a0 a1 a2 a3 a0 a1 a2 a3)
  simp only [Complex.add_re] at h
  rw [← @inner_self_eq_norm_sq ℂ, ← @inner_self_eq_norm_sq ℂ, ← @inner_self_eq_norm_sq ℂ,
    ← @inner_self_eq_norm_sq ℂ, ← @inner_self_eq_norm_sq ℂ]
  exact h

lemma vec4_add (a0 a1 a2 a3 b0 b1 b2 b3 : EuclideanSpace ℂ ι) :
    vec4 a0 a1 a2 a3 + vec4 b0 b1 b2 b3 = vec4 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  ext ⟨g, i⟩; fin_cases g <;> rfl

lemma vec4_sub (a0 a1 a2 a3 b0 b1 b2 b3 : EuclideanSpace ℂ ι) :
    vec4 a0 a1 a2 a3 - vec4 b0 b1 b2 b3 = vec4 (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) := by
  ext ⟨g, i⟩; fin_cases g <;> rfl

lemma vec4_smul (c : ℂ) (a0 a1 a2 a3 : EuclideanSpace ℂ ι) :
    c • vec4 a0 a1 a2 a3 = vec4 (c • a0) (c • a1) (c • a2) (c • a3) := by
  ext ⟨g, i⟩; fin_cases g <;> rfl

lemma vec4_zero : vec4 (0 : EuclideanSpace ℂ ι) 0 0 0 = 0 := by
  ext ⟨g, i⟩; fin_cases g <;> rfl

lemma vec4_inj {a0 a1 a2 a3 b0 b1 b2 b3 : EuclideanSpace ℂ ι}
    (h : vec4 a0 a1 a2 a3 = vec4 b0 b1 b2 b3) : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i
  · exact congrFun (congrArg WithLp.ofLp h) (0, i)
  · exact congrFun (congrArg WithLp.ofLp h) (1, i)
  · exact congrFun (congrArg WithLp.ofLp h) (2, i)
  · exact congrFun (congrArg WithLp.ofLp h) (3, i)

lemma act_H (κ : ℝ) (A : Matrix ι ι ℂ) (v0 v1 v2 v3 : EuclideanSpace ℂ ι) :
    act (auxH κ A) (vec4 v0 v1 v2 v3) =
      vec4 (act A v1 - ((κ⁻¹ : ℝ) : ℂ) • v2) (act A v0) (-(((κ⁻¹ : ℝ) : ℂ) • v0)) 0 := by
  ext ⟨g, i⟩
  simp only [act, auxH, Matrix.sub_mulVec, Matrix.smul_mulVec]
  fin_cases g <;>
    simp [vec4_apply, gX, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma gX_conjTranspose (j : Fin 4) : (gX j)ᴴ = gX j := by
  ext a c
  simp only [Matrix.conjTranspose_apply, gX, Matrix.of_apply]
  split_ifs with h1 h2 h2 <;> simp_all <;> tauto

lemma auxH_herm (κ : ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) : (auxH κ A).IsHermitian := by
  unfold auxH Matrix.IsHermitian Matrix.kronecker
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, gX_conjTranspose, gX_conjTranspose, hA.eq,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

end vec4

end L42

section extra
open L42
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma real_bounds (κ k Y U Z V s : ℝ) (hkκ : k * κ = 1) (hkpos : 0 < k) (hκpos : 0 < κ)
    (hY : 0 < Y) (hU : 0 ≤ U) (hZ0 : 0 ≤ Z) (hs0 : 0 ≤ s)
    (hUY : k * Y ≤ U) (hZ : Z ≤ κ * Y) (hVU : k * U ≤ V)
    (hs2 : s ^ 2 = U ^ 2 + 2 * k ^ 2 * Y ^ 2 + k ^ 4 * Z ^ 2)
    (hb2 : V ^ 2 + 2 * k ^ 2 * U ^ 2 + k ^ 4 * Y ^ 2 = 1) :
    s ^ 2 / (2 * κ ^ 2) ≤ k ^ 4 * Y ^ 2 + k ^ 2 * U ^ 2 ∧
    k ^ 4 * Y ^ 2 + k ^ 2 * U ^ 2 ≤ s ^ 2 / κ ^ 2 ∧
    0 < k ^ 4 * Y ^ 2 + k ^ 2 * U ^ 2 ∧ k ^ 4 * Y ^ 2 + k ^ 2 * U ^ 2 ≤ 1 / 2 ∧ U ≤ s := by
  have hk2 : k ^ 2 * κ ^ 2 = 1 := by rw [← mul_pow, hkκ, one_pow]
  have hinvκ : 1 / κ ^ 2 = k ^ 2 := by field_simp; linarith
  have hkY0 : 0 ≤ k * Y := by positivity
  have hkU : (k * Y) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hkY0 hUY 2
  have hZ2 : Z ^ 2 ≤ (κ * Y) ^ 2 := pow_le_pow_left₀ hZ0 hZ 2
  have hV2 : (k * U) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hVU 2
  have hkZ : k ^ 4 * Z ^ 2 ≤ k ^ 2 * Y ^ 2 := by
    have : k ^ 4 * Z ^ 2 ≤ k ^ 4 * (κ * Y) ^ 2 := mul_le_mul_of_nonneg_left hZ2 (by positivity)
    have e : k ^ 4 * (κ * Y) ^ 2 = (k ^ 2 * κ ^ 2) * (k ^ 2 * Y ^ 2) := by ring
    rw [e, hk2, one_mul] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have e : (k ^ 4 * Y ^ 2 + k ^ 2 * U ^ 2) * (2 * κ ^ 2) =
        2 * (k ^ 2 * κ ^ 2) * (k ^ 2 * Y ^ 2) + 2 * (k ^ 2 * κ ^ 2) * U ^ 2 := by ring
    rw [e, hk2, hs2]
    have e2 : (k * Y) ^ 2 = k ^ 2 * Y ^ 2 := by ring
    rw [e2] at hkU
    linarith
  · rw [le_div_iff₀ (by positivity), hs2]
    have e : (k ^ 4 * Y ^ 2 + k ^ 2 * U ^ 2) * κ ^ 2 =
        (k ^ 2 * κ ^ 2) * (k ^ 2 * Y ^ 2) + (k ^ 2 * κ ^ 2) * U ^ 2 := by ring
    rw [e, hk2]
    have : 0 ≤ k ^ 4 * Z ^ 2 := by positivity
    have : 0 ≤ k ^ 2 * Y ^ 2 := by positivity
    linarith
  · have : 0 < k ^ 4 * Y ^ 2 := by positivity
    have : 0 ≤ k ^ 2 * U ^ 2 := by positivity
    linarith
  · have e2 : (k * U) ^ 2 = k ^ 2 * U ^ 2 := by ring
    have e3 : (k * Y) ^ 2 = k ^ 2 * Y ^ 2 := by ring
    rw [e2] at hV2
    rw [e3] at hkU
    have h4 : k ^ 4 * Y ^ 2 ≤ k ^ 2 * U ^ 2 := by
      have := mul_le_mul_of_nonneg_left hkU (by positivity : (0:ℝ) ≤ k ^ 2)
      nlinarith
    linarith
  · have : U ^ 2 ≤ s ^ 2 := by
      rw [hs2]
      have : 0 ≤ 2 * k ^ 2 * Y ^ 2 := by positivity
      have : 0 ≤ k ^ 4 * Z ^ 2 := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ hU hs0 (by norm_num)).mp this

lemma eigen_bounds (κ k : ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hk : k = κ⁻¹)
    (hkpos : 0 < k) (hAle : ∀ x, ‖act A x‖ ≤ ‖x‖) (hAge : ∀ x, k * ‖x‖ ≤ ‖act A x‖)
    (lam : ℂ) (v : EuclideanSpace ℂ (Fin 4 × ι)) (hv : v ≠ 0)
    (hHv : act (auxH κ A) v = lam • v) (hlam : lam ≠ 0) :
    Real.sqrt 2 * k ≤ ‖lam‖ ∧ ‖lam‖ ≤ Real.sqrt (1 + k ^ 2) := by
  have hv_eta := vec4_eta v
  set v0 := comp 0 v
  set v1 := comp 1 v
  set v2 := comp 2 v
  set v3 := comp 3 v
  have hHv' := hHv
  rw [hv_eta, act_H, ← hk, vec4_smul] at hHv'
  obtain ⟨e0, e1, e2, e3⟩ := vec4_inj hHv'
  have hv3 : v3 = 0 := (smul_eq_zero.mp e3.symm).resolve_left hlam
  have hnv : ‖v‖ ^ 2 = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 + ‖v2‖ ^ 2 := by
    rw [hv_eta, norm_vec4_sq, hv3, norm_zero]; ring
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlamv : ‖lam‖ ^ 2 * ‖v‖ ^ 2 =
      ‖act A v1 - ((k : ℝ) : ℂ) • v2‖ ^ 2 + ‖act A v0‖ ^ 2 + k ^ 2 * ‖v0‖ ^ 2 := by
    have h1 : ‖lam • v‖ ^ 2 = ‖lam‖ ^ 2 * ‖v‖ ^ 2 := by rw [norm_smul, mul_pow]
    rw [← h1, ← hHv, hv_eta, act_H, ← hk, norm_vec4_sq, norm_neg, norm_smul, norm_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkpos]
    ring
  constructor
  · -- lower bound via `v = H (λ⁻¹ v)`
    set z0 := lam⁻¹ • v0
    have hv1 : v1 = act A z0 := by
      rw [act_smul_vec, e1, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    have hv2 : v2 = -(((k : ℝ) : ℂ) • z0) := by
      rw [smul_comm, ← smul_neg, e2, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    have hDz : act A v1 - ((k : ℝ) : ℂ) • v2 = act A (act A z0) + (((k ^ 2 : ℝ)) : ℂ) • z0 := by
      rw [hv1, hv2, smul_neg, sub_neg_eq_add, smul_smul]; push_cast; ring_nf
    have hnv' : ‖v‖ ^ 2 = ‖v0‖ ^ 2 + ‖act A z0‖ ^ 2 + k ^ 2 * ‖z0‖ ^ 2 := by
      rw [hnv, hv1, hv2, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hkpos]; ring
    have hexp : ‖act A (act A z0) + (((k ^ 2 : ℝ)) : ℂ) • z0‖ ^ 2 =
        ‖act A (act A z0)‖ ^ 2 + 2 * k ^ 2 * ‖act A z0‖ ^ 2 + k ^ 4 * ‖z0‖ ^ 2 := by
      rw [@norm_add_sq ℂ, inner_smul_right, act_herm A hA, inner_self_eq_norm_sq_to_K, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [RCLike.ofReal_eq_complex_ofReal, RCLike.re_to_complex]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have hA1 : k * ‖z0‖ ≤ ‖act A z0‖ := hAge z0
    have hA2 : k * ‖act A z0‖ ≤ ‖act A (act A z0)‖ := hAge _
    have hA3 : k * ‖v0‖ ≤ ‖act A v0‖ := hAge v0
    have hsq1 : (k * (k * ‖z0‖)) ^ 2 ≤ ‖act A (act A z0)‖ ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      calc k * (k * ‖z0‖) ≤ k * ‖act A z0‖ := mul_le_mul_of_nonneg_left hA1 hkpos.le
        _ ≤ ‖act A (act A z0)‖ := hA2
    have hsq3 : (k * ‖v0‖) ^ 2 ≤ ‖act A v0‖ ^ 2 := pow_le_pow_left₀ (by positivity) hA3 2
    have hkey : 2 * k ^ 2 * ‖v‖ ^ 2 ≤ ‖lam‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [hlamv, hDz, hexp, hnv']
      have e1 : (k * (k * ‖z0‖)) ^ 2 = k ^ 4 * ‖z0‖ ^ 2 := by ring
      have e2 : (k * ‖v0‖) ^ 2 = k ^ 2 * ‖v0‖ ^ 2 := by ring
      rw [e1] at hsq1; rw [e2] at hsq3
      nlinarith
    have hv2pos : 0 < ‖v‖ ^ 2 := by positivity
    have h2 : 2 * k ^ 2 ≤ ‖lam‖ ^ 2 := le_of_mul_le_mul_right hkey hv2pos
    calc Real.sqrt 2 * k = Real.sqrt (2 * k ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hkpos.le]
      _ ≤ Real.sqrt (‖lam‖ ^ 2) := Real.sqrt_le_sqrt h2
      _ = ‖lam‖ := Real.sqrt_sq (norm_nonneg _)
  · -- upper bound
    have h1 : ‖act A v1 - ((k : ℝ) : ℂ) • v2‖ ≤ ‖v1‖ + k * ‖v2‖ := by
      calc ‖act A v1 - ((k : ℝ) : ℂ) • v2‖ ≤ ‖act A v1‖ + ‖((k : ℝ) : ℂ) • v2‖ := norm_sub_le _ _
        _ ≤ ‖v1‖ + k * ‖v2‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkpos]
          linarith [hAle v1]
    have h2 : ‖act A v1 - ((k : ℝ) : ℂ) • v2‖ ^ 2 ≤ (1 + k ^ 2) * (‖v1‖ ^ 2 + ‖v2‖ ^ 2) := by
      calc ‖act A v1 - ((k : ℝ) : ℂ) • v2‖ ^ 2 ≤ (‖v1‖ + k * ‖v2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (1 + k ^ 2) * (‖v1‖ ^ 2 + ‖v2‖ ^ 2) := by
            nlinarith [sq_nonneg (k * ‖v1‖ - ‖v2‖)]
    have h3 : ‖act A v0‖ ^ 2 ≤ ‖v0‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hAle v0) 2
    have hkey : ‖lam‖ ^ 2 * ‖v‖ ^ 2 ≤ (1 + k ^ 2) * ‖v‖ ^ 2 := by
      rw [hlamv, hnv]
      nlinarith
    have hv2pos : 0 < ‖v‖ ^ 2 := by positivity
    have h4 : ‖lam‖ ^ 2 ≤ 1 + k ^ 2 := le_of_mul_le_mul_right hkey hv2pos
    calc ‖lam‖ = Real.sqrt (‖lam‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (1 + k ^ 2) := Real.sqrt_le_sqrt h4

end extra

open L42

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ℝ) (A : Matrix ι ι ℂ)
    (b : EuclideanSpace ℂ ι) (hκ : 2 ≤ κ) (hA : A.IsHermitian) (hAu : IsUnit A)
    (hA1 : specNorm A ≤ 1) (hAinv : specNorm A⁻¹ ≤ κ) (hb : ‖b‖ = 1) :
    let H := auxH κ A
    let P := kerP κ A
    let e := inputE b
    let D := A * A + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
    let s := ‖act A⁻¹ b‖
    act P e = vec4 0 ((((κ ^ 2)⁻¹ : ℝ) : ℂ) • act D⁻¹ b) (((κ⁻¹ : ℝ) : ℂ) • act (A * D⁻¹) b) 0 ∧
    act (pinv H) e = vec4 (act (A * D⁻¹) b) 0 0 0 ∧
    s ^ 2 / (2 * κ ^ 2) ≤ ‖act P e‖ ^ 2 ∧ ‖act P e‖ ^ 2 ≤ s ^ 2 / κ ^ 2 ∧
    0 < ‖act P e‖ ^ 2 ∧ ‖act P e‖ ^ 2 ≤ 1 / 2 ∧
    act (pinv H) (targetU κ A b) = 0 ∧ ‖act (pinv H) e‖ ≤ ‖act A⁻¹ b‖ ∧
    ∀ (lam : ℂ) (v : EuclideanSpace ℂ (Fin 4 × ι)), v ≠ 0 → act H v = lam • v → lam ≠ 0 →
      Real.sqrt 2 / κ ≤ ‖lam‖ ∧ ‖lam‖ ≤ Real.sqrt (1 + (κ ^ 2)⁻¹) := by
  intro H P e D s
  have hH : H = auxH κ A := rfl
  have hP : P = kerProj H := rfl
  have he : e = vec4 0 b 0 0 := rfl
  have hD : D = A * A + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := rfl
  have hs : s = ‖act A⁻¹ b‖ := rfl
  have htU : targetU κ A b = normalizedVec (act P e) := rfl
  clear_value H P e D s
  -- constants
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = κ⁻¹ := ⟨_, rfl⟩
  have hκpos : 0 < κ := by linarith
  have hkpos : 0 < k := by rw [hk]; exact inv_pos.mpr hκpos
  have hkκ : k * κ = 1 := by rw [hk]; field_simp
  have hε : (κ ^ 2)⁻¹ = k ^ 2 := by rw [hk, inv_pow]
  rw [hε] at hD ⊢
  rw [← hk]
  -- facts on `A`
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAu
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hAinvH : A⁻¹.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_nonsing_inv, hA.eq]
  have hAle : ∀ x, ‖act A x‖ ≤ ‖x‖ := fun x =>
    le_trans (act_norm_le A x) (mul_le_of_le_one_left (norm_nonneg x) hA1)
  have hAinvle : ∀ x, ‖act A⁻¹ x‖ ≤ κ * ‖x‖ := fun x =>
    le_trans (act_norm_le _ x) (mul_le_mul_of_nonneg_right hAinv (norm_nonneg x))
  have hAge : ∀ x, k * ‖x‖ ≤ ‖act A x‖ := by
    intro x
    have h1 : x = act A⁻¹ (act A x) := by rw [← act_mul, hAinvA, act_one]
    have h2 : ‖x‖ ≤ κ * ‖act A x‖ := by
      conv_lhs => rw [h1]
      exact hAinvle _
    have h3 : k * ‖x‖ ≤ k * (κ * ‖act A x‖) := mul_le_mul_of_nonneg_left h2 hkpos.le
    calc k * ‖x‖ ≤ k * (κ * ‖act A x‖) := h3
      _ = ‖act A x‖ := by rw [← mul_assoc, hkκ, one_mul]
  -- facts on `D`
  have hDact : ∀ x, act D x = act A (act A x) + ((k ^ 2 : ℝ) : ℂ) • x := by
    intro x; rw [hD, act_add_mat, act_mul, act_smul_mat, act_one]
  have hAD : A * D = D * A := by
    rw [hD]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have hDdet : IsUnit D.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    set w' : EuclideanSpace ℂ ι := WithLp.toLp 2 w with hw'_def
    have hw' : act D w' = 0 := by
      simp only [act, hw'_def, WithLp.ofLp_toLp, hw]; rfl
    have hw'0 : w' ≠ 0 := by
      intro h; apply hw0
      have : WithLp.ofLp w' = WithLp.ofLp (0 : EuclideanSpace ℂ ι) := by rw [h]
      simpa [hw'_def] using this
    have hinner : inner ℂ w' (act D w') = ((‖act A w'‖ ^ 2 + k ^ 2 * ‖w'‖ ^ 2 : ℝ) : ℂ) := by
      rw [hDact, inner_add_right, inner_smul_right, ← act_herm A hA, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal]
      push_cast; ring
    rw [hw', inner_zero_right] at hinner
    have h0 : ‖act A w'‖ ^ 2 + k ^ 2 * ‖w'‖ ^ 2 = 0 := by exact_mod_cast hinner.symm
    have hpos : 0 < ‖w'‖ := norm_pos_iff.mpr hw'0
    have : 0 < k ^ 2 * ‖w'‖ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖act A w'‖]
  have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hDdet
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDdet
  have hADinv : A * D⁻¹ = D⁻¹ * A := by
    calc A * D⁻¹ = D⁻¹ * D * A * D⁻¹ := by rw [hDinvD, Matrix.one_mul]
      _ = D⁻¹ * (A * D) * D⁻¹ := by rw [hAD]; simp only [Matrix.mul_assoc]
      _ = D⁻¹ * A := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hDDinv, Matrix.mul_one]
  -- the vectors `y = D⁻¹b` and `u = A D⁻¹ b`
  obtain ⟨y, hy_def⟩ : ∃ y, y = act D⁻¹ b := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u, u = act A y := ⟨_, rfl⟩
  have hDy : act D y = b := by rw [hy_def, ← act_mul, hDDinv, act_one]
  have hADb : act (A * D⁻¹) b = u := by rw [act_mul, ← hy_def, hu_def]
  rw [← hy_def, hADb]
  have hb_eq : b = act A u + ((k ^ 2 : ℝ) : ℂ) • y := by rw [← hDy, hDact, hu_def]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, act_zero_vec] at hDy
    rw [← hDy, norm_zero] at hb
    exact zero_ne_one hb
  -- inner product identities
  have hinner_uy : inner ℂ (act A u) y = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [act_herm A hA, ← hu_def, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring
  have hAinv_b : act A⁻¹ b = u + ((k ^ 2 : ℝ) : ℂ) • act A⁻¹ y := by
    rw [hb_eq, act_add_vec, act_smul_vec, ← act_mul, hAinvA, act_one]
  have hinner_u_Ainvy : inner ℂ u (act A⁻¹ y) = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [hu_def, act_herm A hA, ← act_mul, hAAinv, act_one, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring
  have hs2 : s ^ 2 = ‖u‖ ^ 2 + 2 * k ^ 2 * ‖y‖ ^ 2 + k ^ 4 * ‖act A⁻¹ y‖ ^ 2 := by
    rw [hs, hAinv_b, @norm_add_sq ℂ, inner_smul_right, hinner_u_Ainvy, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [RCLike.re_to_complex]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hb2 : ‖act A u‖ ^ 2 + 2 * k ^ 2 * ‖u‖ ^ 2 + k ^ 4 * ‖y‖ ^ 2 = 1 := by
    have h := congrArg (fun z => ‖z‖ ^ 2) hb_eq
    rw [hb, @norm_add_sq ℂ, inner_smul_right, hinner_uy, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    simp only [RCLike.re_to_complex] at h
    rw [← Complex.ofReal_mul, Complex.ofReal_re] at h
    linarith
  -- the kernel projection
  obtain ⟨w, hw_def⟩ : ∃ w : EuclideanSpace ℂ (Fin 4 × ι),
      w = vec4 0 (((k ^ 2 : ℝ) : ℂ) • y) (((k : ℝ) : ℂ) • u) 0 := ⟨_, rfl⟩
  have hHw : act H w = 0 := by
    have hc : ((k ^ 2 : ℝ) : ℂ) - ((k : ℝ) : ℂ) * ((k : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [hw_def, hH, act_H, ← hk, act_smul_vec, ← hu_def, act_zero_vec, smul_zero, neg_zero,
      smul_smul, ← sub_smul, hc, zero_smul, vec4_zero]
  have hw_mem : w ∈ LinearMap.ker (Matrix.toEuclideanLin H) := by
    rw [LinearMap.mem_ker, ← act_eq]; exact hHw
  have horth : ∀ z ∈ LinearMap.ker (Matrix.toEuclideanLin H), inner ℂ (e - w) z = 0 := by
    intro z hz
    rw [LinearMap.mem_ker, ← act_eq] at hz
    have hz' := hz
    rw [vec4_eta z, hH, act_H, ← hk, ← vec4_zero] at hz'
    obtain ⟨h0, -, h2, -⟩ := vec4_inj hz'
    have hz0 : comp 0 z = 0 := by
      have : ((k : ℝ) : ℂ) • comp 0 z = 0 := neg_eq_zero.mp h2
      exact (smul_eq_zero.mp this).resolve_left (by exact_mod_cast hkpos.ne')
    have hz2 : ((k : ℝ) : ℂ) • comp 2 z = act A (comp 1 z) := (sub_eq_zero.mp h0).symm
    rw [vec4_eta z, he, hw_def, vec4_sub, inner_vec4, hz0]
    simp only [sub_zero, inner_zero_left, inner_zero_right, zero_add, add_zero, zero_sub]
    rw [inner_neg_left, inner_smul_left, Complex.conj_ofReal, ← inner_smul_right, hz2,
      ← act_herm A hA]
    have : b - ((k ^ 2 : ℝ) : ℂ) • y = act A u := by rw [hb_eq]; abel
    rw [this, add_neg_cancel]
  have hPe : act P e = w := by
    rw [hP, act_kerProj]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem horth
  -- the pseudoinverse
  have hHH : Hᴴ = H := by rw [hH]; exact auxH_herm κ A hA
  have hNH : (Hᴴ * H).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self H
  have hpinv : ∀ v, act (pinv H) v = act (pinvHerm hNH) (act H v) := by
    intro v
    have h1 : act Hᴴ v = act H v := by rw [hHH]
    show act (pinvHerm hNH * Hᴴ) v = _
    rw [act_mul, h1]
  have hNact : ∀ v, act (Hᴴ * H) v = act H (act H v) := by
    intro v; rw [act_mul, hHH]
  have hHH4 : ∀ v0 : EuclideanSpace ℂ ι, act H (act H (vec4 v0 0 0 0)) = vec4 (act D v0) 0 0 0 := by
    intro v0
    rw [hH, act_H, act_H, ← hk, act_zero_vec, smul_zero, sub_zero, act_zero_vec, smul_zero,
      neg_zero, smul_neg, sub_neg_eq_add, smul_smul, hDact]
    congr 1
    push_cast; ring_nf
  have hHe : act H e = vec4 (act A b) 0 0 0 := by
    rw [hH, he, act_H]; simp [act_zero_vec]
  have hAb : act A b = act D u := by
    rw [← hDy, ← act_mul, hAD, act_mul, hu_def]
  have h1 : act H e = act (Hᴴ * H) (act (Hᴴ * H) (vec4 (act D⁻¹ u) 0 0 0)) := by
    calc act H e = vec4 (act A b) 0 0 0 := hHe
      _ = vec4 (act D u) 0 0 0 := by rw [hAb]
      _ = act H (act H (vec4 u 0 0 0)) := (hHH4 u).symm
      _ = act H (act H (vec4 (act D (act D⁻¹ u)) 0 0 0)) := by
          rw [← act_mul D D⁻¹, hDDinv, act_one]
      _ = act H (act H (act H (act H (vec4 (act D⁻¹ u) 0 0 0)))) := by rw [hHH4 (act D⁻¹ u)]
      _ = act (Hᴴ * H) (act (Hᴴ * H) (vec4 (act D⁻¹ u) 0 0 0)) := by rw [hNact, hNact]
  have hpinv_e : act (pinv H) e = vec4 u 0 0 0 := by
    rw [hpinv, h1, ← act_mul, ← act_mul, pinvHerm_mul_mul _ hNH, hNact, hHH4, ← act_mul, hDDinv,
      act_one]
  -- norms
  have hnPe : ‖act P e‖ ^ 2 = k ^ 4 * ‖y‖ ^ 2 + k ^ 2 * ‖u‖ ^ 2 := by
    rw [hPe, hw_def, norm_vec4_sq, norm_zero, norm_smul, norm_smul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_pos hkpos]
    ring
  have hnpinv : ‖act (pinv H) e‖ = ‖u‖ := by
    rw [hpinv_e]
    have : ‖vec4 u 0 0 0‖ ^ 2 = ‖u‖ ^ 2 := by rw [norm_vec4_sq]; simp
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have hYpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hUY : k * ‖y‖ ≤ ‖u‖ := by rw [hu_def]; exact hAge y
  have hZ : ‖act A⁻¹ y‖ ≤ κ * ‖y‖ := hAinvle y
  have hVU : k * ‖u‖ ≤ ‖act A u‖ := hAge u
  obtain ⟨c1, c2, c3, c4, c5⟩ := real_bounds κ k ‖y‖ ‖u‖ ‖act A⁻¹ y‖ ‖act A u‖ s hkκ hkpos hκpos
    hYpos (norm_nonneg _) (norm_nonneg _) (by rw [hs]; exact norm_nonneg _) hUY hZ hVU hs2 hb2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPe, hw_def]
  · exact hpinv_e
  · rw [hnPe]; exact c1
  · rw [hnPe]; exact c2
  · rw [hnPe]; exact c3
  · rw [hnPe]; exact c4
  · rw [htU, hpinv, normalizedVec, act_smul_vec, hPe, hHw, smul_zero, act_zero_vec]
  · rw [hnpinv, ← hs]; exact c5
  · intro lam v hv hHv hlam
    obtain ⟨l1, l2⟩ := eigen_bounds κ k A hA hk hkpos hAle hAge lam v hv (by rw [← hH]; exact hHv) hlam
    constructor
    · rw [div_eq_mul_inv, ← hk]; exact l1
    · exact l2

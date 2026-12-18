-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:33:28.470686+00:00
-- url     : https://prove2.me/submissions/76c16e73-ce22-4fd6-9c6d-c5c4323b5d90

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Kronecker ComplexOrder
open QuantumCycleColoring.FourColor Matrix

namespace QuantumCycleColoring.FourColor.L37

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A functional calculus for Hermitian matrices through the spectral decomposition. -/
noncomputable def fc {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) *
    star (hH.eigenvectorUnitary : Matrix n n ℂ)

lemma fc_mul {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ) :
    fc hH φ * fc hH ψ = fc hH (fun t => φ t * ψ t) := by
  have hU : star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold fc
  calc (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) *
      ((hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((ψ (hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ))
      = (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)) *
        diagonal (fun i => ((ψ (hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3
        funext i
        push_cast
        ring

lemma fc_id {H : Matrix n n ℂ} (hH : H.IsHermitian) : fc hH (fun t => t) = H := by
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  unfold fc
  exact this.symm

lemma fc_one {H : Matrix n n ℂ} (hH : H.IsHermitian) : fc hH (fun _ => 1) = 1 := by
  have hU : (hH.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  unfold fc
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
  exact hU


lemma fc_herm {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ) : (fc hH φ)ᴴ = fc hH φ := by
  have hd : (diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)))ᴴ =
      diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  unfold fc
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

lemma fc_psd {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ)
    (hφ : ∀ i, 0 ≤ φ (hH.eigenvalues i)) : (fc hH φ).PosSemidef := by
  unfold fc
  have hD : (diagonal (fun i => ((φ (hH.eigenvalues i) : ℝ) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (by intro i; simp only [Pi.zero_apply]; exact_mod_cast hφ i)
  have := hD.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix n n ℂ)
  rwa [← Matrix.star_eq_conjTranspose] at this

lemma fc_sub {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ) :
    fc hH φ - fc hH ψ = fc hH (fun t => φ t - ψ t) := by
  unfold fc
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  congr 3
  funext i
  push_cast
  ring

lemma fc_congr {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ ψ : ℝ → ℝ)
    (h : ∀ i, φ (hH.eigenvalues i) = ψ (hH.eigenvalues i)) : fc hH φ = fc hH ψ := by
  unfold fc
  congr 3
  funext i
  rw [h i]

lemma fc_trace {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ) :
    (fc hH φ).trace = ∑ i, ((φ (hH.eigenvalues i) : ℝ) : ℂ) := by
  have hU : star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  unfold fc
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma fc_le_one {H : Matrix n n ℂ} (hH : H.IsHermitian) (φ : ℝ → ℝ)
    (hφ : ∀ i, φ (hH.eigenvalues i) ≤ 1) : (1 - fc hH φ).PosSemidef := by
  rw [← fc_one hH, fc_sub]
  exact fc_psd hH _ (fun i => by have := hφ i; linarith)

lemma trace_mul_psd {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1

/-- `Re Tr(K W) ≤ Re Tr K` for `K ⪰ 0` and `W ⪯ I`. -/
lemma trace_mul_le {n : Type} [Fintype n] [DecidableEq n] (K W : Matrix n n ℂ)
    (hK : K.PosSemidef) (hW1 : (1 - W).PosSemidef) : (K * W).trace.re ≤ K.trace.re := by
  have h := trace_mul_psd (1 - W) K hW1 hK
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm W K] at h
  linarith

lemma lin_norm_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsPositive) (hS : (1 - T).IsPositive) (v : E) :
    ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hsymm := hT.isSymmetric
  have ha := hT.re_inner_nonneg_left (v - T v)
  have hb := hS.re_inner_nonneg_left (T v)
  have hc := hS.re_inner_nonneg_left v
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, inner_sub_left,
    inner_sub_right] at ha hb hc
  have e1 : inner ℂ (T (T v)) v = inner ℂ (T v) (T v) := hsymm _ _
  have e2 : inner ℂ (T v) v = inner ℂ v (T v) := hsymm _ _
  rw [e1, e2] at ha
  rw [e2] at hc
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  linarith

lemma op_bound {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (hT : T.PosSemidef)
    (hT1 : (1 - T).PosSemidef) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin T v‖ ≤ ‖v‖ := by
  have hL : (Matrix.toEuclideanLin T).IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hT
  have hS : (Matrix.toEuclideanLin (1 - T)).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hT1
  have h1 : Matrix.toEuclideanLin (1 - T) = 1 - Matrix.toEuclideanLin T := by
    rw [map_sub]
    congr 1
    ext w i
    simp
  rw [h1] at hS
  have := lin_norm_sq_le _ hL hS v
  nlinarith [norm_nonneg (Matrix.toEuclideanLin T v), norm_nonneg v]


/-! ### Contractions and the trace norm -/

/-- `W` is a contraction: `Wᴴ W ⪯ I`. -/
def IsContr (W : Matrix n n ℂ) : Prop := (1 - Wᴴ * W).PosSemidef

/-- The Euclidean norm of a vector. -/
noncomputable def nv (v : n → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖

lemma nv_sq (v : n → ℂ) : nv v ^ 2 = (star v ⬝ᵥ v).re := by
  unfold nv
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma nv_nonneg (v : n → ℂ) : 0 ≤ nv v := norm_nonneg _

lemma cauchy (u w : n → ℂ) : ‖star u ⬝ᵥ w‖ ≤ nv u * nv w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ n)
    (WithLp.toLp 2 w : EuclideanSpace ℂ n)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

lemma quad_mul (W : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((Wᴴ * W) *ᵥ v) = star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

lemma IsContr.nv_le {W : Matrix n n ℂ} (hW : IsContr W) (v : n → ℂ) : nv (W *ᵥ v) ≤ nv v := by
  have h := (Complex.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, quad_mul] at h
  have h1 := nv_sq (W *ᵥ v)
  have h2 := nv_sq v
  have := nv_nonneg (W *ᵥ v)
  have := nv_nonneg v
  nlinarith

lemma isContr_of_nv {W : Matrix n n ℂ} (h : ∀ v, nv (W *ᵥ v) ≤ nv v) : IsContr W := by
  unfold IsContr
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, quad_mul]
    have hv := h v
    have h1 := nv_sq (W *ᵥ v)
    have h2 := nv_sq v
    have := nv_nonneg (W *ᵥ v)
    have hre : (star v ⬝ᵥ v - star (W *ᵥ v) ⬝ᵥ (W *ᵥ v)).im = 0 := by
      have a : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
      have b : (star (W *ᵥ v) ⬝ᵥ (W *ᵥ v)).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
      rw [Complex.sub_im, a, b, sub_zero]
    rw [Complex.nonneg_iff]
    refine ⟨?_, hre.symm⟩
    rw [Complex.sub_re]
    nlinarith

lemma isContr_one : IsContr (1 : Matrix n n ℂ) := by
  unfold IsContr
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, sub_self]
  exact Matrix.PosSemidef.zero

lemma IsContr.mul {A B : Matrix n n ℂ} (hA : IsContr A) (hB : IsContr B) : IsContr (A * B) := by
  unfold IsContr at *
  have : (1 : Matrix n n ℂ) - (A * B)ᴴ * (A * B) = (1 - Bᴴ * B) + Bᴴ * (1 - Aᴴ * A) * B := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel
  rw [this]
  exact hB.add (hA.conjTranspose_mul_mul_same B)

lemma IsContr.conjTranspose {W : Matrix n n ℂ} (hW : IsContr W) : IsContr Wᴴ := by
  apply isContr_of_nv
  intro v
  have h1 : nv (Wᴴ *ᵥ v) ^ 2 ≤ nv v * nv (Wᴴ *ᵥ v) := by
    rw [nv_sq]
    have e : star (Wᴴ *ᵥ v) ⬝ᵥ (Wᴴ *ᵥ v) = star v ⬝ᵥ (W *ᵥ (Wᴴ *ᵥ v)) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
    rw [e]
    calc (star v ⬝ᵥ (W *ᵥ (Wᴴ *ᵥ v))).re ≤ ‖star v ⬝ᵥ (W *ᵥ (Wᴴ *ᵥ v))‖ :=
          Complex.re_le_norm _
      _ ≤ nv v * nv (W *ᵥ (Wᴴ *ᵥ v)) := cauchy _ _
      _ ≤ nv v * nv (Wᴴ *ᵥ v) := mul_le_mul_of_nonneg_left (hW.nv_le _) (nv_nonneg v)
  have := nv_nonneg (Wᴴ *ᵥ v)
  have := nv_nonneg v
  nlinarith

lemma isContr_of_psd {W : Matrix n n ℂ} (hW : W.PosSemidef) (hW1 : (1 - W).PosSemidef) :
    IsContr W := by
  apply isContr_of_nv
  intro v
  have := op_bound W hW hW1 (WithLp.toLp 2 v)
  simpa [nv] using this

/-- Trace-norm duality: `|Tr(X W)| ≤ ‖X‖₁` for a contraction `W`. -/
lemma trace_dual_c (X W : Matrix n n ℂ) (hW : IsContr W) : ‖(X * W).trace‖ ≤ traceNorm X := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  set v : n → (n → ℂ) := fun i => (hH.eigenvectorBasis i).ofLp with hv
  have hUv : ∀ j i, U j i = v i j := fun j i => hH.eigenvectorUnitary_apply j i
  have htr : (X * W).trace = ∑ i, star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i)) := by
    have h1 : (X * W).trace = (star U * (W * X) * U).trace := by
      rw [trace_mul_cycle, hU, Matrix.one_mul, trace_mul_comm]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, hUv,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hterm : ∀ i, ‖star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖ ≤ Real.sqrt (hH.eigenvalues i) := by
    intro i
    set y : n → ℂ := X *ᵥ v i with hy
    have hnv : nv (v i) = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 i
      simpa [nv, hv] using this
    have hny : nv y ^ 2 = hH.eigenvalues i := by
      rw [hH.eigenvalues_eq i, nv_sq, hy, ← quad_mul]
      rfl
    calc ‖star (v i) ⬝ᵥ (W *ᵥ y)‖ ≤ nv (v i) * nv (W *ᵥ y) := cauchy _ _
      _ ≤ 1 * nv y := by rw [hnv]; exact mul_le_mul_of_nonneg_left (hW.nv_le y) zero_le_one
      _ = Real.sqrt (hH.eigenvalues i) := by
          rw [one_mul, ← hny, Real.sqrt_sq (nv_nonneg _)]
  rw [htr]
  calc ‖∑ i, star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖
      ≤ ∑ i, ‖star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, Real.sqrt (hH.eigenvalues i) := Finset.sum_le_sum fun i _ => hterm i
    _ = traceNorm X := rfl

lemma traceNorm_nonneg (X : Matrix n n ℂ) : 0 ≤ traceNorm X :=
  Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)

/-- The pseudo-inverse square root profile. -/
noncomputable def pinvSqrt (t : ℝ) : ℝ := if 0 < t then 1 / Real.sqrt t else 0

lemma pinvSqrt_sq_mul (t : ℝ) : pinvSqrt t * t * pinvSqrt t ≤ 1 := by
  unfold pinvSqrt
  split_ifs with h
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr h
    have : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt h.le
    field_simp
    nlinarith
  · simp

lemma mul_pinvSqrt (t : ℝ) (ht : 0 ≤ t) : t * pinvSqrt t = Real.sqrt t := by
  unfold pinvSqrt
  split_ifs with h
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr h
    have : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt h.le
    field_simp
    linarith
  · have : t = 0 := le_antisymm (not_lt.mp h) ht
    simp [this]

/-- The trace norm is attained by a contraction. -/
lemma traceNorm_attain (X : Matrix n n ℂ) :
    ∃ W : Matrix n n ℂ, IsContr W ∧ (X * W).trace = (traceNorm X : ℂ) := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  set G := fc hH pinvSqrt with hG
  have hGh : Gᴴ = G := fc_herm hH _
  refine ⟨G * Xᴴ, ?_, ?_⟩
  · have hXG : IsContr (X * G) := by
      unfold IsContr
      rw [Matrix.conjTranspose_mul, hGh]
      have : G * Xᴴ * (X * G) = fc hH (fun t => pinvSqrt t * t * pinvSqrt t) := by
        rw [show G * Xᴴ * (X * G) = G * (Xᴴ * X) * G by simp only [Matrix.mul_assoc]]
        conv_lhs => rw [show Xᴴ * X = fc hH (fun t => t) from (fc_id hH).symm]
        rw [hG, fc_mul, fc_mul]
      rw [this]
      exact fc_le_one hH _ (fun i => pinvSqrt_sq_mul _)
    have := hXG.conjTranspose
    rwa [Matrix.conjTranspose_mul, hGh] at this
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    conv_lhs => rw [show Xᴴ * X = fc hH (fun t => t) from (fc_id hH).symm]
    rw [hG, fc_mul, fc_trace]
    unfold traceNorm
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : 0 ≤ hH.eigenvalues i := (Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i
    rw [← Complex.ofReal_mul, mul_pinvSqrt _ h0]

lemma traceNorm_add_le (X Y : Matrix n n ℂ) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨W, hW, hT⟩ := traceNorm_attain (X + Y)
  have h1 := trace_dual_c X W hW
  have h2 := trace_dual_c Y W hW
  have : traceNorm (X + Y) = ((X * W).trace + (Y * W).trace).re := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, hT, Complex.ofReal_re]
  rw [this, Complex.add_re]
  linarith [Complex.re_le_norm ((X * W).trace), Complex.re_le_norm ((Y * W).trace)]

lemma trace_le_traceNorm (X : Matrix n n ℂ) : ‖X.trace‖ ≤ traceNorm X := by
  have := trace_dual_c X 1 isContr_one
  rwa [Matrix.mul_one] at this

lemma trace_psd_contr_le (X W : Matrix n n ℂ) (hX : X.PosSemidef) (hW : IsContr W) :
    ‖(X * W).trace‖ ≤ X.trace.re := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have hterm : ∀ k, (vecMulVec (v k) (star (v k)) * W).trace = star (v k) ⬝ᵥ (W *ᵥ v k) := by
    intro k
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have htr : ∀ k, (vecMulVec (v k) (star (v k))).trace.re = nv (v k) ^ 2 := by
    intro k
    rw [nv_sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hv, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum]
  calc ‖∑ k, (vecMulVec (v k) (star (v k)) * W).trace‖
      ≤ ∑ k, ‖(vecMulVec (v k) (star (v k)) * W).trace‖ := norm_sum_le _ _
    _ ≤ ∑ k, (vecMulVec (v k) (star (v k))).trace.re := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hterm, htr, sq]
        calc ‖star (v k) ⬝ᵥ (W *ᵥ v k)‖ ≤ nv (v k) * nv (W *ᵥ v k) := cauchy _ _
          _ ≤ nv (v k) * nv (v k) := mul_le_mul_of_nonneg_left (hW.nv_le _) (nv_nonneg _)

/-- The trace norm of a PSD matrix is its trace. -/
lemma traceNorm_psd (X : Matrix n n ℂ) (hX : X.PosSemidef) : traceNorm X = X.trace.re := by
  apply le_antisymm
  · obtain ⟨W, hW, hT⟩ := traceNorm_attain X
    have := trace_psd_contr_le X W hX hW
    rw [hT, Complex.norm_real, Real.norm_eq_abs] at this
    exact le_trans (le_abs_self _) this
  · exact le_trans (Complex.re_le_norm _) (trace_le_traceNorm X)

lemma traceNorm_neg_le (X : Matrix n n ℂ) : traceNorm (-X) ≤ traceNorm X := by
  obtain ⟨W, hW, hT⟩ := traceNorm_attain (-X)
  have hW' : IsContr (-W) := by
    unfold IsContr at *
    simpa [Matrix.conjTranspose_neg] using hW
  have := trace_dual_c X (-W) hW'
  rw [Matrix.mul_neg, ← Matrix.neg_mul, hT, Complex.norm_real, Real.norm_eq_abs] at this
  exact le_trans (le_abs_self _) this

lemma traceNorm_neg (X : Matrix n n ℂ) : traceNorm (-X) = traceNorm X := by
  apply le_antisymm (traceNorm_neg_le X)
  have := traceNorm_neg_le (-X)
  rwa [neg_neg] at this

lemma traceNorm_sub_comm (X Y : Matrix n n ℂ) : traceNorm (X - Y) = traceNorm (Y - X) := by
  rw [← traceNorm_neg, neg_sub]

/-! ### Frobenius norm -/

lemma frob_sq_c {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    ((frobNorm X ^ 2 : ℝ) : ℂ) = Matrix.trace (X * Xᴴ) := by
  unfold frobNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

lemma frob_sq_re {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    frobNorm X ^ 2 = (Matrix.trace (X * Xᴴ)).re := by
  rw [← frob_sq_c, Complex.ofReal_re]

lemma frob_nonneg {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) : 0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

lemma frob_eq_nv (X : Matrix n n ℂ) : frobNorm X = nv (fun p : n × n => X p.1 p.2) := by
  unfold frobNorm nv
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [PiLp.toLp_apply, Fintype.sum_prod_type]

/-- Cauchy–Schwarz for the Frobenius inner product. -/
lemma frob_cs (A C : Matrix n n ℂ) : ‖(Aᴴ * C).trace‖ ≤ frobNorm A * frobNorm C := by
  have h : (Aᴴ * C).trace = star (fun p : n × n => A p.1 p.2) ⬝ᵥ (fun p : n × n => C p.1 p.2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [h, frob_eq_nv, frob_eq_nv]
  exact cauchy _ _

lemma frob_mul_contr (B W : Matrix n n ℂ) (hW : IsContr Wᴴ) : frobNorm (B * W) ≤ frobNorm B := by
  have h1 : frobNorm (B * W) ^ 2 ≤ frobNorm B ^ 2 := by
    rw [frob_sq_re, frob_sq_re, Matrix.conjTranspose_mul]
    have e : B * W * (Wᴴ * Bᴴ) = B * (W * Wᴴ) * Bᴴ := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_cycle]
    have hK : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
    have h1W : (1 - W * Wᴴ).PosSemidef := by
      have := hW; unfold IsContr at this; rwa [Matrix.conjTranspose_conjTranspose] at this
    have := trace_mul_le (Bᴴ * B) (W * Wᴴ) hK h1W
    rw [Matrix.trace_mul_comm Bᴴ B] at this
    exact this
  have := frob_nonneg (B * W)
  have := frob_nonneg B
  nlinarith

/-- Hölder's inequality `‖A†B‖₁ ≤ ‖A‖_F ‖B‖_F`. -/
lemma holder (A B : Matrix n n ℂ) : traceNorm (Aᴴ * B) ≤ frobNorm A * frobNorm B := by
  obtain ⟨W, hW, hT⟩ := traceNorm_attain (Aᴴ * B)
  have h1 : traceNorm (Aᴴ * B) ≤ ‖(Aᴴ * (B * W)).trace‖ := by
    rw [← Matrix.mul_assoc, hT, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  have h2 := frob_cs A (B * W)
  have h3 := frob_mul_contr B W hW.conjTranspose
  have := frob_nonneg A
  calc traceNorm (Aᴴ * B) ≤ frobNorm A * frobNorm (B * W) := le_trans h1 h2
    _ ≤ frobNorm A * frobNorm B := mul_le_mul_of_nonneg_left h3 (frob_nonneg A)

/-- Trace against a function of a Hermitian matrix, in its eigenbasis. -/
lemma trace_mul_fc {H : Matrix n n ℂ} (hH : H.IsHermitian) (M : Matrix n n ℂ) (φ : ℝ → ℝ) :
    (M * fc hH φ).trace = ∑ k, ((φ (hH.eigenvalues k) : ℝ) : ℂ) *
      (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (M *ᵥ (hH.eigenvectorBasis k).ofLp)) := by
  unfold fc
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUv : ∀ j i, U j i = (hH.eigenvectorBasis i).ofLp j := fun j i => hH.eigenvectorUnitary_apply j i
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply,
    hUv, dotProduct, Matrix.mulVec, Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun j _ => by ring

/-- The sign profile. -/
noncomputable def sgnR (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

lemma sgnR_mul_self (t : ℝ) : sgnR t * t = |t| := by
  unfold sgnR; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]; ring

lemma sgnR_sq (t : ℝ) : sgnR t * sgnR t = 1 := by unfold sgnR; split_ifs <;> norm_num

/-- The Powers–Størmer inequality `‖A − B‖_F² ≤ ‖A² − B²‖₁` for PSD `A, B`. -/
lemma powers_stormer (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    frobNorm (A - B) ^ 2 ≤ traceNorm (A * A - B * B) := by
  have hC : (A - B).IsHermitian := hA.1.sub hB.1
  set J := fc hC sgnR with hJ
  set Ab := fc hC (fun t => |t|) with hAb
  have hid : A - B = fc hC (fun t => t) := (fc_id hC).symm
  have hJC : J * (A - B) = Ab := by
    rw [hid, hJ, fc_mul, hAb]; exact fc_congr hC _ _ (fun i => sgnR_mul_self _)
  have hCJ : (A - B) * J = Ab := by
    rw [hid, hJ, fc_mul, hAb]; exact fc_congr hC _ _ (fun i => by rw [mul_comm]; exact sgnR_mul_self _)
  have hJc : IsContr J := by
    unfold IsContr
    rw [hJ, fc_herm, fc_mul, fc_congr hC _ (fun _ => 1) (fun i => sgnR_sq _), fc_one, sub_self]
    exact Matrix.PosSemidef.zero
  -- `Tr((A² − B²) J) = Tr((A + B)|A − B|)`
  have key : ((A * A - B * B) * J).trace = ((A + B) * Ab).trace := by
    have e2 : (A - B) * (A + B) + (A + B) * (A - B) = (A * A - B * B) + (A * A - B * B) := by
      noncomm_ring
    have t1 : ((A - B) * (A + B) * J).trace = ((A + B) * Ab).trace := by
      rw [Matrix.trace_mul_cycle, hJC, Matrix.trace_mul_comm]
    have t2 : ((A + B) * (A - B) * J).trace = ((A + B) * Ab).trace := by
      rw [Matrix.mul_assoc, hCJ]
    have t3 : (((A - B) * (A + B) + (A + B) * (A - B)) * J).trace =
        ((A * A - B * B + (A * A - B * B)) * J).trace := by rw [e2]
    rw [Matrix.add_mul ((A - B) * (A + B)), Matrix.trace_add, t1, t2,
      Matrix.add_mul (A * A - B * B), Matrix.trace_add] at t3
    have : (2 : ℂ) * ((A * A - B * B) * J).trace = 2 * ((A + B) * Ab).trace := by
      rw [two_mul, two_mul, t3]
    exact mul_left_cancel₀ two_ne_zero this
  -- `Re Tr((A + B)|A − B|) ≥ ‖A − B‖_F²`
  have hlow : frobNorm (A - B) ^ 2 ≤ ((A + B) * Ab).trace.re := by
    set u : n → (n → ℂ) := fun k => (hC.eigenvectorBasis k).ofLp with hu
    have hF : frobNorm (A - B) ^ 2 = ∑ k, hC.eigenvalues k * hC.eigenvalues k := by
      rw [frob_sq_re, hC.eq]
      conv_lhs => rw [show (A - B) * (A - B) = (A - B) * fc hC (fun t => t) by rw [← hid]]
      rw [trace_mul_fc, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.re_ofReal_mul]
      congr 1
      rw [hC.eigenvalues_eq k]
      rfl
    rw [hF, hAb, trace_mul_fc, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Complex.re_ofReal_mul]
    have ha := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (u k))).1
    have hb := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg (u k))).1
    have hl : hC.eigenvalues k = (star (u k) ⬝ᵥ (A *ᵥ u k)).re - (star (u k) ⬝ᵥ (B *ᵥ u k)).re := by
      rw [hC.eigenvalues_eq k, Matrix.sub_mulVec, dotProduct_sub]
      rfl
    have hs : (star (u k) ⬝ᵥ ((A + B) *ᵥ u k)).re =
        (star (u k) ⬝ᵥ (A *ᵥ u k)).re + (star (u k) ⬝ᵥ (B *ᵥ u k)).re := by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    show hC.eigenvalues k * hC.eigenvalues k ≤
      |hC.eigenvalues k| * (star (u k) ⬝ᵥ ((A + B) *ᵥ u k)).re
    rw [hs]
    have habs : |hC.eigenvalues k| ≤ (star (u k) ⬝ᵥ (A *ᵥ u k)).re + (star (u k) ⬝ᵥ (B *ᵥ u k)).re := by
      rw [hl, abs_le]; constructor <;> linarith
    calc hC.eigenvalues k * hC.eigenvalues k = |hC.eigenvalues k| * |hC.eigenvalues k| := by
          rw [← abs_mul, abs_mul_self]
      _ ≤ _ := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  calc frobNorm (A - B) ^ 2 ≤ ((A + B) * Ab).trace.re := hlow
    _ = ((A * A - B * B) * J).trace.re := by rw [key]
    _ ≤ ‖((A * A - B * B) * J).trace‖ := Complex.re_le_norm _
    _ ≤ traceNorm (A * A - B * B) := trace_dual_c _ _ hJc

/-! ### Polar parts and the Uhlmann-type bound (Lemma A.1) -/

lemma ctm_tr_eq_zero (X : Matrix n n ℂ) (h : (Xᴴ * X).trace.re = 0) : X = 0 := by
  have h1 : (Xᴴ * X).trace.re = ∑ i, ∑ j, ‖X j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h1] at h
  ext a b
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X j i‖ ^ 2))).mp h b (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X j b‖ ^ 2))).mp h2 a (Finset.mem_univ _)
  simpa using h3

/-- `|X| = (X†X)^{1/2}`. -/
noncomputable def absM (X : Matrix n n ℂ) : Matrix n n ℂ :=
  fc (Matrix.isHermitian_conjTranspose_mul_self X) Real.sqrt

/-- `|X|^{+}`, the pseudo-inverse of `|X|`. -/
noncomputable def pinvAbs (X : Matrix n n ℂ) : Matrix n n ℂ :=
  fc (Matrix.isHermitian_conjTranspose_mul_self X) pinvSqrt

lemma absM_psd (X : Matrix n n ℂ) : (absM X).PosSemidef :=
  fc_psd _ _ (fun i => Real.sqrt_nonneg _)

lemma absM_herm (X : Matrix n n ℂ) : (absM X)ᴴ = absM X := fc_herm _ _

lemma pinvAbs_herm (X : Matrix n n ℂ) : (pinvAbs X)ᴴ = pinvAbs X := fc_herm _ _

lemma absM_sq (X : Matrix n n ℂ) : absM X * absM X = Xᴴ * X := by
  unfold absM
  rw [fc_mul]
  conv_rhs => rw [← fc_id (Matrix.isHermitian_conjTranspose_mul_self X)]
  apply fc_congr
  intro i
  exact Real.mul_self_sqrt ((Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i)

lemma polar_contr (X : Matrix n n ℂ) : IsContr (X * pinvAbs X) := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  unfold IsContr
  rw [Matrix.conjTranspose_mul, pinvAbs_herm]
  have : pinvAbs X * Xᴴ * (X * pinvAbs X) = fc hH (fun t => pinvSqrt t * t * pinvSqrt t) := by
    rw [show pinvAbs X * Xᴴ * (X * pinvAbs X) = pinvAbs X * (Xᴴ * X) * pinvAbs X by
      simp only [Matrix.mul_assoc]]
    conv_lhs => rw [show Xᴴ * X = fc hH (fun t => t) from (fc_id hH).symm]
    unfold pinvAbs
    rw [fc_mul, fc_mul]
  rw [this]
  exact fc_le_one hH _ (fun i => pinvSqrt_sq_mul _)

lemma polar_adj (X : Matrix n n ℂ) : (X * pinvAbs X)ᴴ * X = absM X := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  rw [Matrix.conjTranspose_mul, pinvAbs_herm, Matrix.mul_assoc]
  conv_lhs => rw [show Xᴴ * X = fc hH (fun t => t) from (fc_id hH).symm]
  unfold pinvAbs absM
  rw [fc_mul]
  apply fc_congr
  intro i
  rw [mul_comm]
  exact mul_pinvSqrt _ ((Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i)

lemma polar_abs (X : Matrix n n ℂ) : X * pinvAbs X * absM X = X := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  set E := fc hH (fun t => 1 - pinvSqrt t * Real.sqrt t) with hE
  have hPi : pinvAbs X * absM X = 1 - E := by
    unfold pinvAbs absM
    rw [fc_mul, hE, ← fc_one hH, fc_sub]
    apply fc_congr; intro i; ring
  have hXE : X * E = 0 := by
    apply ctm_tr_eq_zero
    have hEh : Eᴴ = E := fc_herm _ _
    rw [Matrix.conjTranspose_mul, hEh]
    have : E * Xᴴ * (X * E) = fc hH (fun t => (1 - pinvSqrt t * Real.sqrt t) * t *
        (1 - pinvSqrt t * Real.sqrt t)) := by
      rw [show E * Xᴴ * (X * E) = E * (Xᴴ * X) * E by simp only [Matrix.mul_assoc]]
      conv_lhs => rw [show Xᴴ * X = fc hH (fun t => t) from (fc_id hH).symm]
      rw [hE, fc_mul, fc_mul]
    rw [this, fc_trace, Complex.re_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : 0 ≤ hH.eigenvalues i :=
      (Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i
    unfold pinvSqrt
    split_ifs with h
    · have hs : 0 < Real.sqrt (hH.eigenvalues i) := Real.sqrt_pos.mpr h
      have : 1 / Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = 1 := by
        field_simp
      rw [this]; simp
    · have : hH.eigenvalues i = 0 := le_antisymm (not_lt.mp h) h0
      rw [this]; simp
  rw [Matrix.mul_assoc, hPi, Matrix.mul_sub, Matrix.mul_one, hXE, sub_zero]

lemma frob_conjTranspose (M : Matrix n n ℂ) : frobNorm Mᴴ = frobNorm M := by
  have h : frobNorm Mᴴ ^ 2 = frobNorm M ^ 2 := by
    rw [frob_sq_re, frob_sq_re, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  have := frob_nonneg Mᴴ
  have := frob_nonneg M
  nlinarith [sq_nonneg (frobNorm Mᴴ - frobNorm M), sq_nonneg (frobNorm Mᴴ + frobNorm M)]

lemma frob_contr_mul (V M : Matrix n n ℂ) (hV : IsContr V) : frobNorm (V * M) ≤ frobNorm M := by
  rw [← frob_conjTranspose (V * M), Matrix.conjTranspose_mul, ← frob_conjTranspose M]
  apply frob_mul_contr
  rwa [Matrix.conjTranspose_conjTranspose]

/-- Lemma A.1 (with a contraction): `‖X − U Y‖_F² ≤ ‖X†X − Y†Y‖₁` for some contraction `U`. -/
lemma uhlmann (X Y : Matrix n n ℂ) :
    ∃ U : Matrix n n ℂ, IsContr U ∧ frobNorm (X - U * Y) ^ 2 ≤ traceNorm (Xᴴ * X - Yᴴ * Y) := by
  set V := X * pinvAbs X with hV
  set VY := Y * pinvAbs Y with hVY
  refine ⟨V * VYᴴ, (polar_contr X).mul (polar_contr Y).conjTranspose, ?_⟩
  have hUY : V * VYᴴ * Y = V * absM Y := by rw [Matrix.mul_assoc, hVY, polar_adj Y]
  have hdiff : X - V * VYᴴ * Y = V * (absM X - absM Y) := by
    rw [hUY, Matrix.mul_sub, hV, polar_abs X]
  have h1 : frobNorm (X - V * VYᴴ * Y) ≤ frobNorm (absM X - absM Y) := by
    rw [hdiff]; exact frob_contr_mul _ _ (polar_contr X)
  have h2 := powers_stormer (absM X) (absM Y) (absM_psd X) (absM_psd Y)
  rw [absM_sq, absM_sq] at h2
  have := frob_nonneg (X - V * VYᴴ * Y)
  calc frobNorm (X - V * VYᴴ * Y) ^ 2 ≤ frobNorm (absM X - absM Y) ^ 2 := by gcongr
    _ ≤ traceNorm (Xᴴ * X - Yᴴ * Y) := h2

/-! ### Square roots of a PSD matrix -/

lemma psd_mul_eq_zero {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : (A * B).trace.re = 0) : A * B = 0 := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  have hterm : ∀ i, (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    intro i
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at h
  have hnn : ∀ i, 0 ≤ (A * vecMulVec (v i) (star (v i))).trace.re := fun i => by
    rw [hterm]; exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h
  rw [hv, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : star (v i) ⬝ᵥ (A *ᵥ v i) = 0 := by
    have h1 := Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))
    have h2 := hz i (Finset.mem_univ _)
    rw [hterm] at h2
    apply Complex.ext
    · simpa using h2
    · simpa using h1.2.symm
  have h3 : A *ᵥ v i = 0 := (hA.dotProduct_mulVec_zero_iff (v i)).mp h0
  rw [Matrix.mul_vecMulVec, h3]
  ext p q
  simp


section Roots
variable {R : Matrix n n ℂ} (hR : R.PosSemidef)

/-- `R^{1/2}`. -/
noncomputable def rt : Matrix n n ℂ := fc hR.1 Real.sqrt
/-- `R^{+1/2}`. -/
noncomputable def prt : Matrix n n ℂ := fc hR.1 pinvSqrt
/-- the support projector of `R`. -/
noncomputable def spr : Matrix n n ℂ := fc hR.1 (fun t => pinvSqrt t * Real.sqrt t)

lemma rt_herm : (rt hR)ᴴ = rt hR := fc_herm _ _
lemma prt_herm : (prt hR)ᴴ = prt hR := fc_herm _ _
lemma spr_herm : (spr hR)ᴴ = spr hR := fc_herm _ _
lemma rt_psd : (rt hR).PosSemidef := fc_psd _ _ (fun i => Real.sqrt_nonneg _)

lemma rt_sq : rt hR * rt hR = R := by
  unfold rt
  rw [fc_mul]
  conv_rhs => rw [← fc_id hR.1]
  exact fc_congr _ _ _ (fun i => Real.mul_self_sqrt (hR.eigenvalues_nonneg i))

lemma rt_prt : rt hR * prt hR = spr hR := by
  unfold rt prt spr; rw [fc_mul]; exact fc_congr _ _ _ (fun i => by ring)

lemma prt_rt : prt hR * rt hR = spr hR := by
  unfold rt prt spr; rw [fc_mul]

lemma prt_R_prt : prt hR * R * prt hR = spr hR := by
  rw [congrArg (fun M => prt hR * M * prt hR) (fc_id hR.1).symm]
  unfold prt spr
  rw [fc_mul, fc_mul]
  apply fc_congr
  intro i
  have h0 := hR.eigenvalues_nonneg i
  unfold pinvSqrt
  split_ifs with h
  · have hs : 0 < Real.sqrt (hR.1.eigenvalues i) := Real.sqrt_pos.mpr h
    have : Real.sqrt (hR.1.eigenvalues i) * Real.sqrt (hR.1.eigenvalues i) = hR.1.eigenvalues i :=
      Real.mul_self_sqrt h0
    field_simp
    linarith
  · simp

lemma one_sub_spr : 1 - spr hR = fc hR.1 (fun t => 1 - pinvSqrt t * Real.sqrt t) := by
  unfold spr; rw [← fc_one hR.1, fc_sub]

lemma one_sub_spr_psd : (1 - spr hR).PosSemidef := by
  rw [one_sub_spr]
  apply fc_psd
  intro i
  unfold pinvSqrt
  split_ifs with h
  · have hs : 0 < Real.sqrt (hR.1.eigenvalues i) := Real.sqrt_pos.mpr h
    have : 1 / Real.sqrt (hR.1.eigenvalues i) * Real.sqrt (hR.1.eigenvalues i) = 1 := by
      field_simp
    rw [this]; norm_num
  · norm_num

lemma vanish_profile (t : ℝ) (ht : 0 ≤ t) : t * (1 - pinvSqrt t * Real.sqrt t) = 0 := by
  unfold pinvSqrt
  split_ifs with h
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr h
    have : 1 / Real.sqrt t * Real.sqrt t = 1 := by field_simp
    rw [this]; ring
  · have : t = 0 := le_antisymm (not_lt.mp h) ht
    simp [this]

lemma rt_one_sub_spr : rt hR * (1 - spr hR) = 0 := by
  rw [one_sub_spr]
  unfold rt
  rw [fc_mul]
  have : fc hR.1 (fun t => Real.sqrt t * (1 - pinvSqrt t * Real.sqrt t)) = fc hR.1 (fun _ => 0) := by
    apply fc_congr
    intro i
    have h0 := hR.eigenvalues_nonneg i
    have := vanish_profile _ h0
    rcases lt_or_eq_of_le h0 with h | h
    · have hs : Real.sqrt (hR.1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      have h2 : (1 - pinvSqrt (hR.1.eigenvalues i) * Real.sqrt (hR.1.eigenvalues i)) = 0 := by
        rcases mul_eq_zero.mp this with h3 | h3
        · exact absurd h3 h.ne'
        · exact h3
      rw [h2, mul_zero]
    · rw [← h]; simp
  rw [this]
  unfold fc
  simp

lemma R_one_sub_spr : R * (1 - spr hR) = 0 := by
  calc R * (1 - spr hR) = rt hR * rt hR * (1 - spr hR) := by rw [rt_sq hR]
    _ = 0 := by rw [Matrix.mul_assoc, rt_one_sub_spr, Matrix.mul_zero]

/-- An operator below `R` is supported on the support of `R`. -/
lemma below_support (Pi : Matrix n n ℂ) (hPi : Pi.PosSemidef) (hle : (R - Pi).PosSemidef) :
    Pi * (1 - spr hR) = 0 := by
  apply psd_mul_eq_zero Pi (1 - spr hR) hPi (one_sub_spr_psd hR)
  have h1 := trace_mul_psd (R - Pi) (1 - spr hR) hle (one_sub_spr_psd hR)
  have h2 := trace_mul_psd Pi (1 - spr hR) hPi (one_sub_spr_psd hR)
  rw [Matrix.sub_mul, R_one_sub_spr, zero_sub, Matrix.trace_neg, Complex.neg_re] at h1
  linarith

lemma spr_sandwich (Pi : Matrix n n ℂ) (hPi : Pi.PosSemidef) (hle : (R - Pi).PosSemidef) :
    spr hR * Pi * spr hR = Pi := by
  have h1 := below_support hR Pi hPi hle
  have h2 : Pi * spr hR = Pi := by
    rw [Matrix.mul_sub, Matrix.mul_one] at h1; exact (sub_eq_zero.mp h1).symm
  have h3 : spr hR * Pi = Pi := by
    have := congrArg Matrix.conjTranspose h2
    rwa [Matrix.conjTranspose_mul, spr_herm, hPi.1.eq] at this
  rw [h3, h2]

end Roots

/-! ### Estimates for the rounding -/

lemma frob_add_le' (A B : Matrix n n ℂ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frob_eq_nv, frob_eq_nv, frob_eq_nv]
  unfold nv
  have : (WithLp.toLp 2 (fun p : n × n => (A + B) p.1 p.2) : EuclideanSpace ℂ (n × n)) =
      WithLp.toLp 2 (fun p : n × n => A p.1 p.2) + WithLp.toLp 2 (fun p : n × n => B p.1 p.2) := by
    rw [← WithLp.toLp_add]; rfl
  rw [this]
  exact norm_add_le _ _

lemma frob_sub_ge (A B : Matrix n n ℂ) : frobNorm A - frobNorm B ≤ frobNorm (A - B) := by
  have := frob_add_le' (A - B) B
  rw [sub_add_cancel] at this
  linarith

lemma traceNorm_sub_le (A B : Matrix n n ℂ) : traceNorm (A - B) ≤ traceNorm A + traceNorm B := by
  rw [sub_eq_add_neg]
  have := traceNorm_add_le A (-B)
  rwa [traceNorm_neg] at this

/-- `‖X†MX − Y†MY‖₁ ≤ ‖X − Y‖_F (‖X‖_F + ‖Y‖_F)` for a Hermitian contraction `M`. -/
lemma quad_diff (X Y M : Matrix n n ℂ) (hMh : Mᴴ = M) (hM : IsContr M) :
    traceNorm (Xᴴ * M * X - Yᴴ * M * Y) ≤ frobNorm (X - Y) * (frobNorm X + frobNorm Y) := by
  have e : Xᴴ * M * X - Yᴴ * M * Y = (X - Y)ᴴ * (M * X) + (M * Y)ᴴ * (X - Y) := by
    rw [Matrix.conjTranspose_mul, hMh, Matrix.conjTranspose_sub]
    noncomm_ring
  rw [e]
  have h1 := holder (X - Y) (M * X)
  have h2 := holder (M * Y) (X - Y)
  have h3 := frob_contr_mul M X hM
  have h4 := frob_contr_mul M Y hM
  have h5 := frob_nonneg (X - Y)
  calc traceNorm ((X - Y)ᴴ * (M * X) + (M * Y)ᴴ * (X - Y))
      ≤ traceNorm ((X - Y)ᴴ * (M * X)) + traceNorm ((M * Y)ᴴ * (X - Y)) := traceNorm_add_le _ _
    _ ≤ frobNorm (X - Y) * frobNorm (M * X) + frobNorm (M * Y) * frobNorm (X - Y) := add_le_add h1 h2
    _ ≤ frobNorm (X - Y) * frobNorm X + frobNorm Y * frobNorm (X - Y) := by
        gcongr
    _ = frobNorm (X - Y) * (frobNorm X + frobNorm Y) := by ring

lemma trace_sandwich_le (D M : Matrix n n ℂ) (hD : D.PosSemidef) (hMI : (1 - M).PosSemidef) :
    (D * M * D).trace.re ≤ (D * D).trace.re := by
  rw [Matrix.trace_mul_cycle]
  have hK : (D * D).PosSemidef := by
    have : D * D = Dᴴ * D := by rw [hD.1.eq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self D
  exact trace_mul_le (D * D) M hK hMI

lemma frob_sq_sandwich (A D : Matrix n n ℂ) (hAh : Aᴴ = A) (hDh : Dᴴ = D) :
    frobNorm (A * D) ^ 2 = (D * (A * A) * D).trace.re := by
  rw [frob_sq_re, Matrix.trace_mul_comm, Matrix.conjTranspose_mul, hAh, hDh]
  simp only [Matrix.mul_assoc]

lemma tn_aux (Y U : Matrix n n ℂ) :
    (Yᴴ * (1 - Uᴴ * U) * Y).trace.re = frobNorm Y ^ 2 - frobNorm (U * Y) ^ 2 := by
  rw [frob_sq_re, frob_sq_re, Matrix.trace_mul_comm Y Yᴴ, Matrix.trace_mul_comm (U * Y),
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
    Matrix.mul_assoc]

/-! ### Lemma 3.7 -/

section Rounding
variable {d : Type} [Fintype d] [DecidableEq d]

lemma povm_le_one' {q : ℕ} (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P)
    (i : Fin q) : (1 - P i).PosSemidef := by
  have h : 1 - P i = ∑ k ∈ Finset.univ.erase i, P k := by
    rw [← hP.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    abel
  rw [h]
  exact Matrix.posSemidef_sum _ (fun k _ => hP.1 k)

lemma conjM_psd' (A : Matrix d d ℂ) (hA : A.PosSemidef) : (conjM A).PosSemidef := by
  have h : conjM A = Aᵀ := by
    ext i j
    simp only [conjM, Matrix.map_apply, Matrix.transpose_apply]
    exact hA.1.apply j i
  rw [h]
  exact hA.transpose

lemma trace_sq_one' (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    (Λ * Λ).trace = 1 := by
  have := frob_sq_c Λ
  rw [hΛF, hΛ.1.eq] at this
  simpa using this.symm

lemma D_sq_trace (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    ((Λ ⊗ₖ conjM Λ) * (Λ ⊗ₖ conjM Λ)).trace.re = 1 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_sq_one' Λ hΛ hΛF]
  have hc : (conjM Λ * conjM Λ).trace = star (Λ * Λ).trace := by
    simp [conjM, Matrix.trace, Matrix.mul_apply, map_sum]
  rw [hc, trace_sq_one' Λ hΛ hΛF]
  simp

end Rounding

end QuantumCycleColoring.FourColor.L37

set_option maxHeartbeats 1000000 in
open QuantumCycleColoring.FourColor.L37 in
/-- Lemma 3.7 (POVM rounding in `Λ`-norm), with `K = 6`. -/
theorem solution : ∃ K : ℝ, 0 < K ∧
    ∀ (d : Type) [Fintype d] [DecidableEq d] (P : Fin 4 → Matrix (d × d) (d × d) ℂ),
      FuchsVdGraaf.IsPOVM P →
      ∀ (Z : Matrix (d × d) (d × d) ℂ), Z.PosSemidef → (1 - Z).PosSemidef →
      ∀ (Λ : Matrix d d ℂ), Λ.PosSemidef → frobNorm Λ = 1 →
      ∃ P' : Fin 4 → Matrix (d × d) (d × d) ℂ, FuchsVdGraaf.IsPOVM P' ∧ P' 0 = Z ∧
        ∀ i : Fin 4, i ≠ 0 →
          lamNorm Λ (P i - P' i) ≤ K * Real.sqrt (lamNorm Λ (P 0 - Z)) := by
  refine ⟨6, by norm_num, ?_⟩
  intro d _ _ P hP Z hZ hZI Λ hΛ hΛF
  set D := Λ ⊗ₖ conjM Λ with hDdef
  have hD : D.PosSemidef := hΛ.kronecker (conjM_psd' Λ hΛ)
  have hDh : Dᴴ = D := hD.1.eq
  have hDD := D_sq_trace Λ hΛ hΛF
  rw [← hDdef] at hDD
  set R := 1 - P 0 with hRdef
  have hR : R.PosSemidef := povm_le_one' P hP 0
  have hRI : (1 - R).PosSemidef := by rw [hRdef, sub_sub_cancel]; exact hP.1 0
  set S := 1 - Z with hSdef
  have hS : S.PosSemidef := hZI
  have hSI : (1 - S).PosSemidef := by rw [hSdef, sub_sub_cancel]; exact hZ
  have hsum4 : P 0 + P 1 + P 2 + P 3 = 1 := by rw [← hP.2, Fin.sum_univ_four]
  have hsumR : P 1 + P 2 + P 3 = R := by rw [hRdef, ← hsum4]; abel
  have hle : ∀ i : Fin 4, i ≠ 0 → (R - P i).PosSemidef := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · have : R - P 1 = P 2 + P 3 := by rw [← hsumR]; abel
      simp only [Fin.mk_one, Fin.isValue]; rw [this]; exact (hP.1 2).add (hP.1 3)
    · have : R - P 2 = P 1 + P 3 := by rw [← hsumR]; abel
      show (R - P 2).PosSemidef; rw [this]; exact (hP.1 1).add (hP.1 3)
    · have : R - P 3 = P 1 + P 2 := by rw [← hsumR]; abel
      show (R - P 3).PosSemidef; rw [this]; exact (hP.1 1).add (hP.1 2)
  set Rh := rt hR with hRh
  set Rp := prt hR with hRp
  set Pr := spr hR with hPr
  set Sh := rt hS with hSh
  have hRhh : Rhᴴ = Rh := rt_herm hR
  have hShh : Shᴴ = Sh := rt_herm hS
  set c : ℂ := ((1 / 3 : ℝ) : ℂ) with hc
  have hc0 : (0 : ℂ) ≤ c := by rw [hc]; exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 3)
  set M : Fin 4 → Matrix (d × d) (d × d) ℂ := fun i => Rp * P i * Rp + c • (1 - Pr) with hMdef
  have hMpsd : ∀ i, (M i).PosSemidef := by
    intro i
    have h1 := (hP.1 i).conjTranspose_mul_mul_same Rp
    rw [prt_herm] at h1
    exact h1.add ((one_sub_spr_psd hR).smul hc0)
  have hMh : ∀ i, (M i)ᴴ = M i := fun i => (hMpsd i).1.eq
  have hMsum : M 1 + M 2 + M 3 = 1 := by
    simp only [hMdef]
    have e1 : Rp * P 1 * Rp + c • (1 - Pr) + (Rp * P 2 * Rp + c • (1 - Pr)) +
        (Rp * P 3 * Rp + c • (1 - Pr)) = Rp * (P 1 + P 2 + P 3) * Rp + (3 * c) • (1 - Pr) := by
      simp only [Matrix.mul_add, Matrix.add_mul, add_smul]
      rw [show (3 : ℂ) * c = c + c + c by ring, add_smul, add_smul]
      abel
    rw [e1, hsumR, prt_R_prt]
    have : (3 : ℂ) * c = 1 := by rw [hc]; push_cast; norm_num
    rw [this, one_smul, add_sub_cancel]
  have hMc : ∀ i : Fin 4, i ≠ 0 → IsContr (M i) := by
    intro i hi
    apply isContr_of_psd (hMpsd i)
    fin_cases i
    · exact absurd rfl hi
    · have : 1 - M 1 = M 2 + M 3 := by rw [← hMsum]; abel
      simp only [Fin.mk_one, Fin.isValue]; rw [this]; exact (hMpsd 2).add (hMpsd 3)
    · have : 1 - M 2 = M 1 + M 3 := by rw [← hMsum]; abel
      show (1 - M 2).PosSemidef; rw [this]; exact (hMpsd 1).add (hMpsd 3)
    · have : 1 - M 3 = M 1 + M 2 := by rw [← hMsum]; abel
      show (1 - M 3).PosSemidef; rw [this]; exact (hMpsd 1).add (hMpsd 2)
  have hRhM : ∀ i : Fin 4, i ≠ 0 → Rh * M i * Rh = P i := by
    intro i hi
    simp only [hMdef]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, rt_one_sub_spr,
      Matrix.zero_mul, smul_zero, add_zero]
    rw [show Rh * (Rp * P i * Rp) * Rh = (Rh * Rp) * P i * (Rp * Rh) by
      simp only [Matrix.mul_assoc], rt_prt, prt_rt]
    exact spr_sandwich hR (P i) (hP.1 i) (hle i hi)
  -- the weighted square roots
  set X := Rh * D with hX
  set Y := Sh * D with hY
  have hXX : Xᴴ * X = D * R * D := by
    rw [hX, Matrix.conjTranspose_mul, hRhh, hDh,
      show D * Rh * (Rh * D) = D * (Rh * Rh) * D by simp only [Matrix.mul_assoc], rt_sq hR]
  have hYY : Yᴴ * Y = D * S * D := by
    rw [hY, Matrix.conjTranspose_mul, hShh, hDh,
      show D * Sh * (Sh * D) = D * (Sh * Sh) * D by simp only [Matrix.mul_assoc], rt_sq hS]
  set ε := lamNorm Λ (P 0 - Z) with hε
  have hεdef : ε = traceNorm (D * (P 0 - Z) * D) := rfl
  have hεXY : traceNorm (Xᴴ * X - Yᴴ * Y) = ε := by
    rw [hXX, hYY, hεdef, ← traceNorm_neg]
    congr 1
    rw [hRdef, hSdef]
    noncomm_ring
  obtain ⟨U, hU, hUb⟩ := uhlmann X Y
  rw [hεXY] at hUb
  have hε0 : 0 ≤ ε := traceNorm_nonneg _
  have hdiff : frobNorm (X - U * Y) ≤ Real.sqrt ε := by
    rw [← Real.sqrt_sq (frob_nonneg (X - U * Y))]
    exact Real.sqrt_le_sqrt hUb
  have hXn : frobNorm X ≤ 1 := by
    have h := frob_sq_sandwich Rh D hRhh hDh
    rw [rt_sq hR] at h
    have h2 := trace_sandwich_le D R hD hRI
    have : frobNorm X ^ 2 ≤ 1 := by rw [hX, h]; linarith
    nlinarith [frob_nonneg X]
  have hYn : frobNorm Y ≤ 1 := by
    have h := frob_sq_sandwich Sh D hShh hDh
    rw [rt_sq hS] at h
    have h2 := trace_sandwich_le D S hD hSI
    have : frobNorm Y ^ 2 ≤ 1 := by rw [hY, h]; linarith
    nlinarith [frob_nonneg Y]
  have hUYn : frobNorm (U * Y) ≤ frobNorm Y := frob_contr_mul U Y hU
  -- the rounded POVM
  set P' : Fin 4 → Matrix (d × d) (d × d) ℂ := ![Z, Sh * (Uᴴ * M 1 * U + (1 - Uᴴ * U)) * Sh,
    Sh * (Uᴴ * M 2 * U) * Sh, Sh * (Uᴴ * M 3 * U) * Sh] with hP'def
  have hK : ∀ K : Matrix (d × d) (d × d) ℂ, K.PosSemidef → (Sh * K * Sh).PosSemidef := by
    intro K hK
    have := hK.conjTranspose_mul_mul_same Sh
    rwa [hShh] at this
  have hP'p : FuchsVdGraaf.IsPOVM P' := by
    refine ⟨fun x => ?_, ?_⟩
    · fin_cases x
      · exact hZ
      · exact hK _ (((hMpsd 1).conjTranspose_mul_mul_same U).add hU)
      · exact hK _ ((hMpsd 2).conjTranspose_mul_mul_same U)
      · exact hK _ ((hMpsd 3).conjTranspose_mul_mul_same U)
    · rw [Fin.sum_univ_four]
      show Z + Sh * (Uᴴ * M 1 * U + (1 - Uᴴ * U)) * Sh + Sh * (Uᴴ * M 2 * U) * Sh +
        Sh * (Uᴴ * M 3 * U) * Sh = 1
      have e : Z + Sh * (Uᴴ * M 1 * U + (1 - Uᴴ * U)) * Sh + Sh * (Uᴴ * M 2 * U) * Sh +
          Sh * (Uᴴ * M 3 * U) * Sh = Z + Sh * (Uᴴ * (M 1 + M 2 + M 3) * U + (1 - Uᴴ * U)) * Sh := by
        noncomm_ring
      rw [e, hMsum, Matrix.mul_one, add_sub_cancel, Matrix.mul_one, rt_sq hS, hSdef, add_sub_cancel]
  refine ⟨P', hP'p, rfl, ?_⟩
  intro i hi
  have hDPD : D * P i * D = Xᴴ * M i * X := by
    rw [← hRhM i hi, hX, Matrix.conjTranspose_mul, hRhh, hDh]
    simp only [Matrix.mul_assoc]
  have hq := quad_diff X (U * Y) (M i) (hMh i) (hMc i hi)
  have hqb : traceNorm (Xᴴ * M i * X - (U * Y)ᴴ * M i * (U * Y)) ≤ 2 * Real.sqrt ε := by
    have hsum2 : frobNorm X + frobNorm (U * Y) ≤ 2 := by linarith
    have hsum0 : 0 ≤ frobNorm X + frobNorm (U * Y) := add_nonneg (frob_nonneg _) (frob_nonneg _)
    have hm := mul_le_mul hdiff hsum2 hsum0 (Real.sqrt_nonneg ε)
    linarith
  show traceNorm (D * (P i - P' i) * D) ≤ 6 * Real.sqrt ε
  have hcase : i = 1 ∨ i = 2 ∨ i = 3 := by
    fin_cases i
    · exact absurd rfl hi
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  rcases hcase with rfl | rfl | rfl
  · have hDP'D : D * P' 1 * D = (U * Y)ᴴ * M 1 * (U * Y) + Yᴴ * (1 - Uᴴ * U) * Y := by
      show D * (Sh * (Uᴴ * M 1 * U + (1 - Uᴴ * U)) * Sh) * D = _
      rw [Matrix.conjTranspose_mul, hY, Matrix.conjTranspose_mul, hShh, hDh]
      noncomm_ring
    have e : D * (P 1 - P' 1) * D =
        (Xᴴ * M 1 * X - (U * Y)ᴴ * M 1 * (U * Y)) - Yᴴ * (1 - Uᴴ * U) * Y := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hDPD, hDP'D]
      abel
    rw [e]
    have hT : (Yᴴ * (1 - Uᴴ * U) * Y).PosSemidef := hU.conjTranspose_mul_mul_same Y
    have hTn : traceNorm (Yᴴ * (1 - Uᴴ * U) * Y) = frobNorm Y ^ 2 - frobNorm (U * Y) ^ 2 := by
      rw [traceNorm_psd _ hT]
      exact tn_aux Y U
    have hYX : frobNorm Y ^ 2 - frobNorm X ^ 2 ≤ ε := by
      have h1 := frob_sq_sandwich Sh D hShh hDh
      have h2 := frob_sq_sandwich Rh D hRhh hDh
      rw [rt_sq hS] at h1
      rw [rt_sq hR] at h2
      rw [hY, hX, h1, h2]
      have : D * S * D - D * R * D = D * (P 0 - Z) * D := by
        rw [hSdef, hRdef]; noncomm_ring
      rw [← Complex.sub_re, ← Matrix.trace_sub, this, hεdef]
      exact le_trans (Complex.re_le_norm _) (trace_le_traceNorm _)
    have hε2 : ε ≤ 2 := by
      rw [hεdef]
      have e2 : D * (P 0 - Z) * D = D * P 0 * D - D * Z * D := by noncomm_ring
      rw [e2]
      have h1 := traceNorm_sub_le (D * P 0 * D) (D * Z * D)
      have hp0 : (D * P 0 * D).PosSemidef := by
        have := (hP.1 0).conjTranspose_mul_mul_same D; rwa [hDh] at this
      have hz : (D * Z * D).PosSemidef := by
        have := hZ.conjTranspose_mul_mul_same D; rwa [hDh] at this
      rw [traceNorm_psd _ hp0, traceNorm_psd _ hz] at h1
      have a1 := trace_sandwich_le D (P 0) hD (povm_le_one' P hP 0)
      have a2 := trace_sandwich_le D Z hD hZI
      linarith
    have hsq : ε ≤ 2 * Real.sqrt ε := by
      have hs := Real.sq_sqrt hε0
      have hs2 : Real.sqrt ε ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg ε]
    have hXUY : frobNorm X ^ 2 - frobNorm (U * Y) ^ 2 ≤ 2 * Real.sqrt ε := by
      have h1 := frob_sub_ge X (U * Y)
      have h2 := frob_nonneg (U * Y)
      have h3 := frob_nonneg X
      nlinarith
    calc traceNorm ((Xᴴ * M 1 * X - (U * Y)ᴴ * M 1 * (U * Y)) - Yᴴ * (1 - Uᴴ * U) * Y)
        ≤ traceNorm (Xᴴ * M 1 * X - (U * Y)ᴴ * M 1 * (U * Y)) +
          traceNorm (Yᴴ * (1 - Uᴴ * U) * Y) := traceNorm_sub_le _ _
      _ ≤ 6 * Real.sqrt ε := by rw [hTn]; linarith
  · have hDP'D : D * P' 2 * D = (U * Y)ᴴ * M 2 * (U * Y) := by
      show D * (Sh * (Uᴴ * M 2 * U) * Sh) * D = _
      rw [Matrix.conjTranspose_mul, hY, Matrix.conjTranspose_mul, hShh, hDh]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, hDPD, hDP'D]
    linarith [hqb, Real.sqrt_nonneg ε]
  · have hDP'D : D * P' 3 * D = (U * Y)ᴴ * M 3 * (U * Y) := by
      show D * (Sh * (Uᴴ * M 3 * U) * Sh) * D = _
      rw [Matrix.conjTranspose_mul, hY, Matrix.conjTranspose_mul, hShh, hDh]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, hDPD, hDP'D]
    linarith [hqb, Real.sqrt_nonneg ε]


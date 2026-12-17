-- Prove2me | solution 1 for PerfCompQPS.fixedci_instance
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-17T08:36:01.997511+00:00
-- url     : https://prove2.me/submissions/c49b3b03-8ada-49eb-bcaa-ebf6510a7cbf

import Definitions.hex_71.hex_6a.Def_PerfCompQPS_FixedCI
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants
import Theorems.hex_82.hex_26.Thm_PerfCompQPS_eq_4_2

open Matrix NovyPQZK.Main
open scoped ComplexOrder MatrixOrder Kronecker

namespace FixedCIInstance

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sqrt_eq_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    psdSqrt A = cfc Real.sqrt A := by
  rw [psdSqrt, dif_pos hA, hA.cfc_eq]
  rfl

/-- `psdSqrt` is the unique positive semidefinite square root. -/
theorem psdSqrt_unique {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : B * B = A) : psdSqrt A = B := by
  rw [sqrt_eq_cfc hA.1, ← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt A hA.nonneg]
  exact CFC.sqrt_unique h hB.nonneg

theorem psdSqrt_diagonal (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    psdSqrt (Matrix.diagonal fun i => (p i : ℂ)) =
      Matrix.diagonal fun i => ((Real.sqrt (p i) : ℝ) : ℂ) := by
  apply psdSqrt_unique
  · exact Matrix.PosSemidef.diagonal fun i => by simpa using hp i
  · exact Matrix.PosSemidef.diagonal fun i => by simpa using Real.sqrt_nonneg (p i)
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]

theorem fidelity_diagonal (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    fidelity (Matrix.diagonal fun i => (p i : ℂ)) (Matrix.diagonal fun i => (q i : ℂ)) =
      ∑ i, Real.sqrt (p i * q i) := by
  unfold fidelity
  rw [psdSqrt_diagonal p hp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hpq : (fun i => ((Real.sqrt (p i) : ℝ) : ℂ) * (q i : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ)) =
      fun i => ((p i * q i : ℝ) : ℂ) := by
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (hp i)]
  rw [hpq, psdSqrt_diagonal _ (fun i => mul_nonneg (hp i) (hq i)), Matrix.trace_diagonal,
    Complex.re_sum]
  simp

theorem trace_mul_re_nonneg {A ρ : Matrix ι ι ℂ} (hA : A.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (A * ρ).trace.re := by
  let S := CFC.sqrt ρ
  have hs : Sᴴ = S := (CFC.sqrt_nonneg ρ).isSelfAdjoint.star_eq
  have hs2 : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hpos := (hA.conjTranspose_mul_mul_same S).trace_nonneg
  rw [hs, Matrix.trace_mul_cycle, hs2, Matrix.trace_mul_comm] at hpos
  exact (Complex.nonneg_iff.mp hpos).1

/-- Cauchy–Schwarz for the positive form `(X, Y) ↦ Re Tr(X Q Y ρ)`. -/
theorem cauchy_schwarz {Q K ρ : Matrix ι ι ℂ} (hQ : Q.PosSemidef) (hK : K.IsHermitian)
    (hρ : ρ.PosSemidef) :
    (Q * K * ρ).trace.re ^ 2 ≤ (Q * ρ).trace.re * (K * Q * K * ρ).trace.re := by
  have hconj : (K * Q * ρ).trace.re = (Q * K * ρ).trace.re := by
    have h := Matrix.trace_conjTranspose (K * Q * ρ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hK.eq, hQ.1.eq, hρ.1.eq,
      Matrix.mul_assoc, Matrix.trace_mul_comm] at h
    rw [← Matrix.mul_assoc] at h
    rw [show (K * Q * ρ).trace = star (Q * K * ρ).trace by rw [h, star_star]]
    simp
  have key : ∀ t : ℝ, 0 ≤ (K * Q * K * ρ).trace.re * (t * t) +
      (-2 * (Q * K * ρ).trace.re) * t + (Q * ρ).trace.re := by
    intro t
    have hM := hQ.conjTranspose_mul_mul_same (1 - (t : ℂ) • K)
    have hh : (1 - (t : ℂ) • K)ᴴ = 1 - (t : ℂ) • K := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hK.eq]
      simp
    rw [hh] at hM
    have h := trace_mul_re_nonneg hM hρ
    have expand : (1 - (t : ℂ) • K) * Q * (1 - (t : ℂ) • K) * ρ =
        Q * ρ - (t : ℂ) • (K * Q * ρ) - (t : ℂ) • (Q * K * ρ) +
          ((t : ℂ) * t) • (K * Q * K * ρ) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
        smul_smul, Matrix.mul_assoc]
      abel
    rw [expand, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul] at h
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero] at h
    rw [hconj] at h
    nlinarith [h]
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

end General

/-! ### The real inequality behind `s⋆` -/

theorem le_of_sq_le_sq' {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (le_abs_self x).trans (abs_le_of_sq_le_sq h hy)

theorem cs_two (u1 u2 a1 a2 : ℝ) :
    (u1 * a1 + u2 * a2) ^ 2 ≤ (u1 ^ 2 + u2 ^ 2) * (a1 ^ 2 + a2 ^ 2) := by
  nlinarith [sq_nonneg (u1 * a2 - u2 * a1)]

theorem vsum_bound {v1 v2 b s2 s3 : ℝ} (hv1n : 0 ≤ v1) (hv2n : 0 ≤ v2) (hv1 : v1 ^ 2 = b)
    (hv2 : v2 ^ 2 = 1 - b) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 3) (hs2 : s2 ^ 2 = 2) (hs3 : s3 ^ 2 = 3)
    (hs2n : 0 < s2) (hs3n : 0 < s3) : v1 + v2 ≤ s3 * (1 + s2) / 3 := by
  have hvv2 : (v1 * v2) ^ 2 ≤ (s2 / 3) ^ 2 := by
    rw [mul_pow, hv1, hv2, div_pow, hs2]
    nlinarith
  have hvv : v1 * v2 ≤ s2 / 3 := le_of_sq_le_sq' (by positivity) hvv2
  have h1 : (v1 + v2) ^ 2 = 1 + 2 * (v1 * v2) := by
    have e : (v1 + v2) ^ 2 = v1 ^ 2 + v2 ^ 2 + 2 * (v1 * v2) := by ring
    rw [e, hv1, hv2]
    ring
  have h2 : (s3 * (1 + s2) / 3) ^ 2 = 1 + 2 * (s2 / 3) := by
    have e : (s3 * (1 + s2) / 3) ^ 2 = s3 ^ 2 * (1 + 2 * s2 + s2 ^ 2) / 9 := by ring
    rw [e, hs3, hs2]
    ring
  apply le_of_sq_le_sq' (by positivity)
  rw [h1, h2]
  linarith

theorem sStar_eq : PerfCompQPS.sStar =
    (1 + (1 + Real.sqrt 2) * Real.sqrt 2 * Real.sqrt 3 / 6) / 2 := by
  unfold PerfCompQPS.sStar
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos : 0 < Real.sqrt 2 * Real.sqrt 3 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 3) = 6 := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [h6]
  congr 1
  congr 1
  rw [div_eq_div_iff hpos.ne' (by norm_num)]
  linear_combination (-(1 + Real.sqrt 2)) * hsq

theorem final_bound {F1 F2 γ b : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 3)
    (hF1 : 0 ≤ F1) (h1 : F1 ≤ Real.sqrt (γ * b) + Real.sqrt ((1 - γ) * (1 - b)))
    (h2 : F2 = Real.sqrt (γ * (1 / 2)) + Real.sqrt ((1 - γ) * (1 / 2))) :
    (1 / 2 * F1 + 1 / 2 * F2) ^ 2 ≤ PerfCompQPS.sStar := by
  have hu1 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0
  have hu2 : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have hv1 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0
  have hv2 : Real.sqrt (1 - b) ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hhalf : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num)]
  have hF2 : F2 = (Real.sqrt γ + Real.sqrt (1 - γ)) * (Real.sqrt 2 / 2) := by
    rw [h2, Real.sqrt_mul hγ0, Real.sqrt_mul (by linarith), hhalf]
    ring
  have hF1' : F1 ≤ Real.sqrt γ * Real.sqrt b + Real.sqrt (1 - γ) * Real.sqrt (1 - b) := by
    rwa [Real.sqrt_mul hγ0, Real.sqrt_mul (by linarith)] at h1
  have hF2n : 0 ≤ F2 := by rw [hF2]; positivity
  have hP : F1 + F2 ≤ Real.sqrt γ * (Real.sqrt b + Real.sqrt 2 / 2) +
      Real.sqrt (1 - γ) * (Real.sqrt (1 - b) + Real.sqrt 2 / 2) := by
    have e : Real.sqrt γ * (Real.sqrt b + Real.sqrt 2 / 2) +
        Real.sqrt (1 - γ) * (Real.sqrt (1 - b) + Real.sqrt 2 / 2) =
        (Real.sqrt γ * Real.sqrt b + Real.sqrt (1 - γ) * Real.sqrt (1 - b)) +
          (Real.sqrt γ + Real.sqrt (1 - γ)) * (Real.sqrt 2 / 2) := by ring
    rw [e, ← hF2]
    linarith
  have hnorm : (Real.sqrt γ ^ 2 + Real.sqrt (1 - γ) ^ 2) *
      ((Real.sqrt b + Real.sqrt 2 / 2) ^ 2 + (Real.sqrt (1 - b) + Real.sqrt 2 / 2) ^ 2) =
      2 + Real.sqrt 2 * (Real.sqrt b + Real.sqrt (1 - b)) := by
    have e : (Real.sqrt b + Real.sqrt 2 / 2) ^ 2 + (Real.sqrt (1 - b) + Real.sqrt 2 / 2) ^ 2 =
        Real.sqrt b ^ 2 + Real.sqrt (1 - b) ^ 2 + Real.sqrt 2 * (Real.sqrt b + Real.sqrt (1 - b)) +
          Real.sqrt 2 ^ 2 / 2 := by ring
    rw [e, hu1, hu2, hv1, hv2, hs2]
    ring
  have hsq : (F1 + F2) ^ 2 ≤ 2 + Real.sqrt 2 * (Real.sqrt b + Real.sqrt (1 - b)) :=
    (pow_le_pow_left₀ (by linarith) hP 2).trans ((cs_two _ _ _ _).trans_eq hnorm)
  have hsum := vsum_bound (Real.sqrt_nonneg b) (Real.sqrt_nonneg (1 - b)) hv1 hv2 hb0 hb hs2 hs3
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
  have hfin := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg 2)
  have e1 : (1 / 2 * F1 + 1 / 2 * F2) ^ 2 = (F1 + F2) ^ 2 / 4 := by ring
  have e2 : Real.sqrt 2 * (Real.sqrt 3 * (1 + Real.sqrt 2) / 3) =
      (1 + Real.sqrt 2) * Real.sqrt 2 * Real.sqrt 3 / 3 := by ring
  rw [sStar_eq, e1]
  linarith

/-! ### Partial traces -/

section PartialTrace

variable {L W : Type} [Fintype L] [DecidableEq L] [Fintype W] [DecidableEq W]

theorem K_mul_apply (X : Matrix W W ℂ) {Z : Type} (M : Matrix (L × W) Z ℂ) (i : L) (k : W)
    (z : Z) : (((1 : Matrix L L ℂ) ⊗ₖ X) * M) (i, k) z = ∑ m, X k m * M (i, m) z := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Matrix.kroneckerMap_apply]
  · intro j _ hj
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hj]
  · simp

theorem mul_K_apply (Y : Matrix W W ℂ) {Z : Type} (M : Matrix Z (L × W) ℂ) (z : Z) (i : L)
    (l : W) : (M * ((1 : Matrix L L ℂ) ⊗ₖ Y)) z (i, l) = ∑ m, M z (i, m) * Y m l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Matrix.kroneckerMap_apply]
  · intro j _ hj
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hj]
  · simp

theorem ptl_conj (X Y : Matrix W W ℂ) (ρ : Matrix (L × W) (L × W) ℂ) :
    WildeQIT.partialTraceLeft (((1 : Matrix L L ℂ) ⊗ₖ X) * ρ * ((1 : Matrix L L ℂ) ⊗ₖ Y)) =
      X * WildeQIT.partialTraceLeft ρ * Y := by
  ext k l
  simp only [WildeQIT.partialTraceLeft, Matrix.of_apply, mul_K_apply, K_mul_apply]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem ptl_kronecker (A : Matrix L L ℂ) (B : Matrix W W ℂ) :
    WildeQIT.partialTraceLeft (A ⊗ₖ B) = A.trace • B := by
  ext k l
  simp [WildeQIT.partialTraceLeft, Matrix.kroneckerMap_apply, Matrix.trace, Finset.sum_mul]

theorem trace_ptl (M : Matrix (L × W) (L × W) ℂ) :
    (WildeQIT.partialTraceLeft M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, WildeQIT.partialTraceLeft, Matrix.of_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem ptl_posSemidef {M : Matrix (L × W) (L × W) ℂ} (hM : M.PosSemidef) :
    (WildeQIT.partialTraceLeft M).PosSemidef := by
  have h : WildeQIT.partialTraceLeft M =
      ∑ i, M.submatrix (fun k : W => (i, k)) (fun k : W => (i, k)) := by
    ext k l
    simp [WildeQIT.partialTraceLeft, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun i _ => hM.submatrix _

end PartialTrace

section Register

variable {μ W : Type} [Fintype μ] [DecidableEq μ] [Fintype W] [DecidableEq W]

/-- Trace out the calibration qubit `A` of a matrix on `(A, M', W)`. -/
def trA (M : Matrix ((Bool × μ) × W) ((Bool × μ) × W) ℂ) : Matrix (μ × W) (μ × W) ℂ :=
  M.submatrix (fun p => ((false, p.1), p.2)) (fun p => ((false, p.1), p.2)) +
    M.submatrix (fun p => ((true, p.1), p.2)) (fun p => ((true, p.1), p.2))

/-- `|1⟩⟨1|_A ⊗ E`, written as in `calibGamma`. -/
def liftE (E : Matrix (μ × W) (μ × W) ℂ) : Matrix ((Bool × μ) × W) ((Bool × μ) × W) ℂ :=
  Matrix.of fun (x x' : (Bool × μ) × W) =>
    if x.1.1 = true ∧ x'.1.1 = true then E (x.1.2, x.2) (x'.1.2, x'.2) else 0

theorem trace_trA (M : Matrix ((Bool × μ) × W) ((Bool × μ) × W) ℂ) :
    (trA M).trace = M.trace := by
  simp [trA, Matrix.trace, Fintype.sum_prod_type, Finset.sum_add_distrib, add_comm]

theorem ptl_trA (M : Matrix ((Bool × μ) × W) ((Bool × μ) × W) ℂ) :
    WildeQIT.partialTraceLeft (trA M) = WildeQIT.partialTraceLeft M := by
  ext k l
  simp [trA, WildeQIT.partialTraceLeft, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib, add_comm]

theorem trA_posSemidef {M : Matrix ((Bool × μ) × W) ((Bool × μ) × W) ℂ} (hM : M.PosSemidef) :
    (trA M).PosSemidef :=
  (hM.submatrix _).add (hM.submatrix _)

theorem trace_liftE (E : Matrix (μ × W) (μ × W) ℂ) (M : Matrix ((Bool × μ) × W) ((Bool × μ) × W) ℂ) :
    (liftE E * M).trace =
      (E * M.submatrix (fun p : μ × W => ((true, p.1), p.2))
        (fun p : μ × W => ((true, p.1), p.2))).trace := by
  simp [liftE, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]

private def regEquiv : ((Bool × μ) × W) → Bool × (μ × W) := fun x => (x.1.1, (x.1.2, x.2))

theorem liftE_eq (E : Matrix (μ × W) (μ × W) ℂ) :
    liftE E = ((Matrix.diagonal fun a : Bool => if a then (1 : ℂ) else 0) ⊗ₖ E).submatrix
      regEquiv regEquiv := by
  ext ⟨⟨a, m⟩, x⟩ ⟨⟨a', m'⟩, x'⟩
  cases a <;> cases a' <;> simp [liftE, regEquiv, Matrix.kroneckerMap_apply]

theorem one_sub_liftE_eq (E : Matrix (μ × W) (μ × W) ℂ) :
    1 - liftE E = ((Matrix.diagonal fun a : Bool => if a then (0 : ℂ) else 1) ⊗ₖ
      (1 : Matrix (μ × W) (μ × W) ℂ) +
      (Matrix.diagonal fun a : Bool => if a then (1 : ℂ) else 0) ⊗ₖ (1 - E)).submatrix
      regEquiv regEquiv := by
  ext ⟨⟨a, m⟩, x⟩ ⟨⟨a', m'⟩, x'⟩
  cases a <;> cases a' <;>
    simp [liftE, regEquiv, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sub_apply] <;>
    tauto

theorem diagT_psd : (Matrix.diagonal fun a : Bool => if a then (1 : ℂ) else 0).PosSemidef :=
  Matrix.PosSemidef.diagonal fun a => by cases a <;> simp

theorem diagF_psd : (Matrix.diagonal fun a : Bool => if a then (0 : ℂ) else 1).PosSemidef :=
  Matrix.PosSemidef.diagonal fun a => by cases a <;> simp

theorem liftE_psd {E : Matrix (μ × W) (μ × W) ℂ} (hE : E.PosSemidef) : (liftE E).PosSemidef := by
  rw [liftE_eq]
  exact (diagT_psd.kronecker hE).submatrix _

theorem one_sub_liftE_psd {E : Matrix (μ × W) (μ × W) ℂ} (hE : (1 - E).PosSemidef) :
    (1 - liftE E).PosSemidef := by
  rw [one_sub_liftE_eq]
  exact ((diagF_psd.kronecker Matrix.PosSemidef.one).add (diagT_psd.kronecker hE)).submatrix _

end Register

/-! ### The marginal bound -/

section Marginal

variable {W : Type} [Fintype W] [DecidableEq W]

theorem psdSqrt_eq_sqrt {A : Matrix W W ℂ} (hA : A.PosSemidef) : psdSqrt A = CFC.sqrt A := by
  rw [sqrt_eq_cfc hA.1, ← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt A hA.nonneg]

/-- For the maximally mixed reference state, the fidelity is `Tr √ω / √d`. -/
theorem fidelity_scalar {ω : Matrix W W ℂ} (hω : ω.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    fidelity ω (c • (1 : Matrix W W ℂ)) = (Real.sqrt c • CFC.sqrt ω).trace.re := by
  have hR : (CFC.sqrt ω).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ω)
  have hRR : CFC.sqrt ω * CFC.sqrt ω = ω := CFC.sqrt_mul_sqrt_self ω hω.nonneg
  unfold fidelity
  rw [psdSqrt_eq_sqrt hω]
  have hmid : CFC.sqrt ω * (c • (1 : Matrix W W ℂ)) * CFC.sqrt ω = c • ω := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hRR]
  rw [hmid, psdSqrt_unique (hω.smul hc) (hR.smul (Real.sqrt_nonneg c))]
  rw [smul_mul_smul_comm, hRR, ← Real.sqrt_mul hc, Real.sqrt_mul_self hc]

/-- The weight `1/√(d r)` (zero at `r = 0`). -/
noncomputable def wt (d : ℝ) (r : ℝ) : ℝ := (Real.sqrt (d * r))⁻¹

/-- The kernel indicator. -/
noncomputable def ker0 (r : ℝ) : ℝ := if r = 0 then 1 else 0

theorem wt_identity {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) :
    wt d r * r * wt d r + d⁻¹ * ker0 r = d⁻¹ := by
  unfold wt ker0
  rcases hr.eq_or_lt with h | h
  · subst h; simp
  · rw [if_neg h.ne']
    have hs : Real.sqrt (d * r) ^ 2 = d * r := Real.sq_sqrt (by positivity)
    have hpos : 0 < Real.sqrt (d * r) := Real.sqrt_pos.mpr (by positivity)
    field_simp
    nlinarith [hs]

theorem wt_root {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) :
    wt d r * r = Real.sqrt d⁻¹ * Real.sqrt r := by
  unfold wt
  rcases hr.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.sqrt_mul hd.le, Real.sqrt_inv]
    have h1 : 0 < Real.sqrt r := Real.sqrt_pos.mpr h
    have h2 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
    have h3 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
    field_simp
    nlinarith [h3]

end Marginal

theorem ptl_add {L W : Type} [Fintype L] (A B : Matrix (L × W) (L × W) ℂ) :
    WildeQIT.partialTraceLeft (A + B) =
      WildeQIT.partialTraceLeft A + WildeQIT.partialTraceLeft B := by
  ext k l
  simp [WildeQIT.partialTraceLeft, Finset.sum_add_distrib]

open PerfCompQPS in
theorem marginal_bound {μ : Type} [Fintype μ] [DecidableEq μ] {w : ℕ}
    (E : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ)
    (hE0 : E.PosSemidef) (hE1 : (1 - E).PosSemidef)
    (hno : ∀ τ : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ, IsDensity τ →
        WildeQIT.partialTraceLeft τ = ((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ) →
        (E * τ).trace.re ≤ 1 / 3)
    (ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ)
    (hρ : IsDensity ρ) (m0 : μ) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 / 3 ∧
      0 ≤ fidelity (WildeQIT.partialTraceLeft ρ) (((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ)) ∧
      fidelity (WildeQIT.partialTraceLeft ρ) (((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ)) ≤
        Real.sqrt (calibGamma E ρ * b) + Real.sqrt ((1 - calibGamma E ρ) * (1 - b)) := by
  classical
  set d : ℝ := 2 ^ w with hd_def
  have hd : 0 < d := by positivity
  set ω := WildeQIT.partialTraceLeft ρ with hω_def
  have hω : ω.PosSemidef := ptl_posSemidef hρ.1
  have hscalar : ((2 : ℂ) ^ w)⁻¹ • (1 : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) =
      d⁻¹ • (1 : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hd_def]
    split <;> simp [Complex.real_smul]
  have hspec : ∀ r ∈ spectrum ℝ ω, 0 ≤ r := fun r hr => spectrum_nonneg_of_nonneg hω.nonneg hr
  have hfin := ω.finite_real_spectrum
  set X := cfc (wt d) ω with hX_def
  set P0 := cfc ker0 ω with hP0_def
  have hXh : X.IsHermitian := (cfc_predicate (wt d) ω : IsSelfAdjoint X).isHermitian
  have hP0 : P0.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (cfc_nonneg fun r _ => by unfold ker0; split <;> norm_num)
  have hXωX : X * ω * X + d⁻¹ • P0 = d⁻¹ • (1 : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) := by
    have e1 := cfc_mul (fun r => wt d r * r) (wt d) ω (hfin.continuousOn _) (hfin.continuousOn _)
    have e2 := cfc_mul (wt d) (fun r => r) ω (hfin.continuousOn _) (hfin.continuousOn _)
    rw [cfc_id' ℝ ω] at e2
    have e3 := cfc_const_mul d⁻¹ ker0 ω (hfin.continuousOn _)
    have e4 := cfc_add (a := ω) (fun r => wt d r * r * wt d r) (fun r => d⁻¹ * ker0 r)
      (hfin.continuousOn _) (hfin.continuousOn _)
    have e5 : cfc (fun r => wt d r * r * wt d r + d⁻¹ * ker0 r) ω = cfc (fun _ : ℝ => d⁻¹) ω :=
      cfc_congr fun r hr => wt_identity hd (hspec r hr)
    rw [cfc_const d⁻¹ ω, Algebra.algebraMap_eq_smul_one] at e5
    rw [← e2, ← e1, ← e3, ← e4, e5]
  have hXω : X * ω = Real.sqrt d⁻¹ • CFC.sqrt ω := by
    have e2 := cfc_mul (wt d) (fun r => r) ω (hfin.continuousOn _) (hfin.continuousOn _)
    rw [cfc_id' ℝ ω] at e2
    rw [← e2, ← psdSqrt_eq_sqrt hω, sqrt_eq_cfc hω.1, ← cfc_const_mul (Real.sqrt d⁻¹) Real.sqrt ω]
    exact cfc_congr fun r hr => wt_root hd (hspec r hr)
  -- the operator `K = I ⊗ X` and the test state
  set K := (1 : Matrix (Bool × μ) (Bool × μ) ℂ) ⊗ₖ X with hK_def
  have hK : K.IsHermitian := by
    change Kᴴ = K
    rw [hK_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hXh.eq]
  set P := Matrix.diagonal fun ℓ : Bool × μ => if ℓ = (false, m0) then (1 : ℂ) else 0 with hP_def
  have hPpsd : P.PosSemidef := Matrix.PosSemidef.diagonal fun ℓ => by dsimp; split <;> simp
  have hPtr : P.trace = 1 := by simp [hP_def, Matrix.trace_diagonal]
  set D := P ⊗ₖ (d⁻¹ • P0) with hD_def
  have hDpsd : D.PosSemidef := hPpsd.kronecker (hP0.smul (inv_nonneg.mpr hd.le))
  have hKρK : (K * ρ * K).PosSemidef := by
    have h := hρ.1.conjTranspose_mul_mul_same K
    rwa [hK.eq] at h
  set T := K * ρ * K + D with hT_def
  have hTpsd : T.PosSemidef := hKρK.add hDpsd
  have hTptl : WildeQIT.partialTraceLeft T = d⁻¹ • (1 : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) := by
    rw [hT_def, ptl_add, hK_def, ptl_conj, hD_def, ptl_kronecker, hPtr, one_smul, ← hXωX]
  have hTtr : T.trace = 1 := by
    rw [← trace_ptl, hTptl, Matrix.trace_smul, Matrix.trace_one]
    simp [hd_def, Complex.real_smul]
  set τ := trA T with hτ_def
  have hτ : IsDensity τ := ⟨trA_posSemidef hTpsd, by rw [hτ_def, trace_trA, hTtr]⟩
  have hτm : WildeQIT.partialTraceLeft τ = ((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ) := by
    rw [hτ_def, ptl_trA, hTptl, hscalar]
  have hsound := hno τ hτ hτm
  -- the two branches of the Cauchy–Schwarz estimate
  set Et := liftE E with hEt_def
  have hEt : Et.PosSemidef := liftE_psd hE0
  have hEt' : (1 - Et).PosSemidef := one_sub_liftE_psd hE1
  have hγ : calibGamma E ρ = (Et * ρ).trace.re := rfl
  have hγ' : ((1 - Et) * ρ).trace.re = 1 - calibGamma E ρ := by
    rw [hγ, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2, Complex.sub_re, Complex.one_re]
  set b := (Et * T).trace.re with hb_def
  have hb0 : 0 ≤ b := trace_mul_re_nonneg hEt hTpsd
  have hb13 : b ≤ 1 / 3 := by
    have hsplit : (E * τ).trace.re =
        (E * T.submatrix (fun p : μ × (Fin w → Bool) => ((false, p.1), p.2))
          (fun p : μ × (Fin w → Bool) => ((false, p.1), p.2))).trace.re +
          b := by
      rw [hb_def, hEt_def, trace_liftE, hτ_def, trA, Matrix.mul_add, Matrix.trace_add,
        Complex.add_re]
    have := trace_mul_re_nonneg hE0 (hTpsd.submatrix (fun p : μ × (Fin w → Bool) => ((false, p.1), p.2)))
    linarith
  have h1b : ((1 - Et) * T).trace.re = 1 - b := by
    rw [hb_def, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hTtr, Complex.sub_re,
      Complex.one_re]
  have hcyc : ∀ Q : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ,
      (K * Q * K * ρ).trace = (Q * (K * ρ * K)).trace := by
    intro Q
    calc (K * Q * K * ρ).trace = (K * (Q * K * ρ)).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * K * ρ * K).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hbranch : ∀ Q : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ,
      Q.PosSemidef → (K * Q * K * ρ).trace.re ≤ (Q * T).trace.re := by
    intro Q hQ
    rw [hcyc, hT_def, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    linarith [trace_mul_re_nonneg hQ hDpsd]
  have hc1 := cauchy_schwarz hEt hK hρ.1
  have hc2 := cauchy_schwarz hEt' hK hρ.1
  have hb1 := hbranch Et hEt
  have hb2 := hbranch (1 - Et) hEt'
  rw [← hb_def] at hb1
  rw [h1b] at hb2
  have hg0 : 0 ≤ calibGamma E ρ := trace_mul_re_nonneg hEt hρ.1
  have hg1 : 0 ≤ 1 - calibGamma E ρ := hγ' ▸ trace_mul_re_nonneg hEt' hρ.1
  rw [← hγ] at hc1
  rw [hγ'] at hc2
  -- the fidelity is `Re Tr(K ρ)`
  have hKρ : (K * ρ).trace = (X * ω).trace := by
    have h := ptl_conj (L := Bool × μ) X 1 ρ
    rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at h
    rw [← trace_ptl, h]
  have hF : fidelity ω (((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ)) = (K * ρ).trace.re := by
    rw [hscalar, fidelity_scalar hω (inv_nonneg.mpr hd.le), hKρ, hXω]
  have hsplit : (K * ρ).trace.re = (Et * K * ρ).trace.re + ((1 - Et) * K * ρ).trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.add_mul,
      add_sub_cancel, Matrix.one_mul]
  refine ⟨b, hb0, hb13, ?_, ?_⟩
  · rw [hscalar, fidelity_scalar hω (inv_nonneg.mpr hd.le), Matrix.trace_smul, Complex.smul_re]
    have := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ω)).trace_nonneg
    exact mul_nonneg (Real.sqrt_nonneg _) (Complex.nonneg_iff.mp this).1
  · rw [hF, hsplit]
    have k1 : (Et * K * ρ).trace.re ≤ Real.sqrt (calibGamma E ρ * b) :=
      (le_abs_self _).trans (Real.abs_le_sqrt (hc1.trans (mul_le_mul_of_nonneg_left hb1 hg0)))
    have k2 : ((1 - Et) * K * ρ).trace.re ≤ Real.sqrt ((1 - calibGamma E ρ) * (1 - b)) :=
      (le_abs_self _).trans (Real.abs_le_sqrt (hc2.trans (mul_le_mul_of_nonneg_left hb2 hg1)))
    linarith

/-! ### The yes case -/

theorem fidelity_sigma (w : ℕ) : fidelity (PerfCompQPS.sigmaQQ w) (PerfCompQPS.sigmaQQ w) = 1 := by
  have h : PerfCompQPS.sigmaQQ w = Matrix.diagonal fun _ : (Bool × Bool) × (Fin w → Bool) =>
      ((((2 : ℝ) ^ (w + 2))⁻¹ : ℝ) : ℂ) := by
    unfold PerfCompQPS.sigmaQQ
    rw [Matrix.smul_one_eq_diagonal]
    congr 1
    funext _
    push_cast
    rfl
  rw [h, fidelity_diagonal _ _ (fun _ => by positivity) (fun _ => by positivity)]
  simp only [Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (w + 2))⁻¹),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Fintype.card_prod, Fintype.card_bool, pow_add]
  calc (4 : ℝ) * 2 ^ w * ((2 ^ 2)⁻¹ * (2 ^ w)⁻¹) = (4 * (2 ^ 2)⁻¹) * (2 ^ w * (2 ^ w)⁻¹) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ (by positivity)]; norm_num

open PerfCompQPS in
theorem yes_case {μ : Type} [Fintype μ] [DecidableEq μ] {w : ℕ}
    (E : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ)
    (τ : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ) (hτ : IsDensity τ)
    (hτm : WildeQIT.partialTraceLeft τ = ((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ))
    (hacc : 2 / 3 ≤ (E * τ).trace.re) :
    ∃ ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ,
      IsDensity ρ ∧ nqq E ρ = sigmaQQ w ∧ 1 ≤ fidelity (nqq E ρ) (sigmaQQ w) ^ 2 := by
  classical
  set p := (E * τ).trace.re with hp_def
  have hp : 0 < p := by linarith
  set q : ℝ := 1 / (2 * p) with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq_def, div_le_one (by positivity)]; linarith
  set c : Bool → ℂ := fun a => if a then (q : ℂ) else ((1 - q : ℝ) : ℂ) with hc_def
  set ρ := ((Matrix.diagonal c) ⊗ₖ τ).submatrix regEquiv regEquiv with hρ_def
  have hc : (Matrix.diagonal c).PosSemidef := Matrix.PosSemidef.diagonal fun a => by
    cases a
    · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hq1)
    · exact Complex.zero_le_real.mpr hq0
  have hcsum : c false + c true = 1 := by simp [hc_def]
  have hρpsd : ρ.PosSemidef := (hc.kronecker hτ.1).submatrix _
  have hρtr : ρ.trace = 1 := by
    have h : ρ.trace = (c false + c true) * τ.trace := by
      simp [hρ_def, regEquiv, Matrix.trace, Fintype.sum_prod_type, Fintype.sum_bool,
        Matrix.kroneckerMap_apply, Finset.mul_sum, add_mul, Finset.sum_add_distrib] <;> ring
    rw [h, hcsum, hτ.2, one_mul]
  have hptl : WildeQIT.partialTraceLeft ρ = ((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ) := by
    rw [← hτm]
    ext k l
    have h : WildeQIT.partialTraceLeft ρ k l =
        (c false + c true) * WildeQIT.partialTraceLeft τ k l := by
      simp [hρ_def, regEquiv, WildeQIT.partialTraceLeft, Fintype.sum_prod_type, Fintype.sum_bool,
        Matrix.kroneckerMap_apply, Finset.mul_sum, add_mul, Finset.sum_add_distrib] <;> ring
    rw [h, hcsum, one_mul]
  have hγ : calibGamma E ρ = 1 / 2 := by
    have hblock : ρ.submatrix (fun p : μ × (Fin w → Bool) => ((true, p.1), p.2))
        (fun p => ((true, p.1), p.2)) = (q : ℂ) • τ := by
      ext x y
      simp [hρ_def, regEquiv, Matrix.kroneckerMap_apply, hc_def]
    change (liftE E * ρ).trace.re = 1 / 2
    rw [trace_liftE, hblock, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      ← hp_def, hq_def]
    field_simp
  have hn : nqq E ρ = sigmaQQ w := by
    unfold nqq sigmaQQ calibR
    rw [hγ, hptl]
    ext ⟨⟨f, z⟩, i⟩ ⟨⟨g, t⟩, j⟩
    cases f <;> cases g <;> cases z <;> cases t <;> by_cases hij : i = j <;>
      simp [hij, Matrix.one_apply, pow_add] <;> ring
  refine ⟨ρ, ⟨hρpsd, hρtr⟩, hn, ?_⟩
  rw [hn, fidelity_sigma]
  norm_num

end FixedCIInstance

open PerfCompQPS FixedCIInstance

theorem solution {μ : Type} [Fintype μ] [DecidableEq μ] (w : ℕ)
    (E : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ)
    (hE0 : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    ((∃ τ : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ, IsDensity τ ∧
        WildeQIT.partialTraceLeft τ = ((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ) ∧
        2 / 3 ≤ (E * τ).trace.re) →
      ∃ ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ,
        IsDensity ρ ∧ nqq E ρ = sigmaQQ w ∧ 1 ≤ fidelity (nqq E ρ) (sigmaQQ w) ^ 2) ∧
    ((∀ τ : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ, IsDensity τ →
        WildeQIT.partialTraceLeft τ = ((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ) →
        (E * τ).trace.re ≤ 1 / 3) →
      ∀ ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ,
        IsDensity ρ → fidelity (nqq E ρ) (sigmaQQ w) ^ 2 ≤ sStar) := by
  classical
  refine ⟨fun ⟨τ, hτ, hτm, hacc⟩ => yes_case E τ hτ hτm hacc, fun hno ρ hρ => ?_⟩
  obtain ⟨m0⟩ : Nonempty μ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := hρ.2
    simp [Matrix.trace] at h1
  obtain ⟨b, hb0, hb13, hF1n, hF1⟩ := marginal_bound E hE0 hE1 hno ρ hρ m0
  rw [eq_4_2 w E hE0 hE1 ρ hρ]
  have hg0 : 0 ≤ calibGamma E ρ := trace_mul_re_nonneg (liftE_psd hE0) hρ.1
  have hg1 : calibGamma E ρ ≤ 1 := by
    have h := trace_mul_re_nonneg (one_sub_liftE_psd hE1) hρ.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2, Complex.sub_re,
      Complex.one_re] at h
    change 0 ≤ 1 - calibGamma E ρ at h
    linarith
  have hF2 : fidelity (calibR E ρ) ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) =
      Real.sqrt (calibGamma E ρ * (1 / 2)) + Real.sqrt ((1 - calibGamma E ρ) * (1 / 2)) := by
    have hR : calibR E ρ = Matrix.diagonal fun z : Bool =>
        (((if z then calibGamma E ρ else 1 - calibGamma E ρ) : ℝ) : ℂ) := by
      unfold calibR
      congr 1
      funext z
      cases z <;> simp
    have hH : (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ) =
        Matrix.diagonal fun _ : Bool => (((1 / 2 : ℝ)) : ℂ) := by
      rw [Matrix.smul_one_eq_diagonal]
      congr 1
      funext _
      push_cast
      rfl
    rw [hR, hH, fidelity_diagonal _ _ (fun z => by cases z <;> simp [hg0, hg1])
      (fun _ => by norm_num), Fintype.sum_bool]
    simp
  exact final_bound hg0 hg1 hb0 hb13 hF1n hF1 hF2

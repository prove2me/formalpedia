-- Prove2me | solution 1 for PDPCPolar.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:06:36.303482+00:00
-- url     : https://prove2.me/submissions/56e01a1f-c7e9-4e59-b309-7129428e6c74

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_b5.hex_f9.Def_PDPCPolar_EACSS

open Matrix
open scoped ComplexOrder

open PDPCPolar

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace L4

variable {d : ℕ} [hd : Fact d.Prime]

lemma prim : IsPrimitiveRoot (omega d) d := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp d hd.out.ne_zero

lemma omega_pow_mod (n : ℕ) : omega d ^ (n % d) = omega d ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n d]
  rw [pow_add, pow_mul, prim.pow_eq_one, one_pow, mul_one]

lemma omegaPow_add (x y : ZMod d) : omegaPow (x + y) = omegaPow x * omegaPow y := by
  have : NeZero d := ⟨hd.out.ne_zero⟩
  unfold omegaPow
  rw [ZMod.val_add, omega_pow_mod, pow_add]

lemma omegaPow_zero : omegaPow (0 : ZMod d) = 1 := by
  unfold omegaPow; simp

lemma omegaPow_neg (x : ZMod d) : omegaPow (-x) * omegaPow x = 1 := by
  rw [← omegaPow_add, neg_add_cancel, omegaPow_zero]

lemma omegaPow_norm (x : ZMod d) : ‖omegaPow x‖ = 1 := by
  unfold omegaPow
  rw [norm_pow, prim.norm'_eq_one hd.out.ne_zero, one_pow]

lemma omegaPow_star (x : ZMod d) : star (omegaPow x) = omegaPow (-x) := by
  have h1 := omegaPow_neg x
  have h2 : star (omegaPow x) * omegaPow x = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    have := omegaPow_norm x
    rw [Complex.normSq_eq_norm_sq, this]; simp
  have hne : omegaPow x ≠ 0 := by
    intro h; have := omegaPow_norm x; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

lemma charsum (k : ZMod d) : ∑ x : ZMod d, omegaPow (x * k) = if k = 0 then (d : ℂ) else 0 := by
  have : NeZero d := ⟨hd.out.ne_zero⟩
  by_cases hk : k = 0
  · subst hk
    simp [omegaPow_zero, ZMod.card]
  · rw [if_neg hk]
    rw [Fintype.sum_equiv (Equiv.mulRight₀ k hk) (fun x => omegaPow (x * k)) (fun y => omegaPow y)
      (fun x => rfl)]
    unfold omegaPow
    have h : ∑ y : ZMod d, omega d ^ y.val = ∑ n ∈ Finset.range d, omega d ^ n := by
      apply Finset.sum_nbij' (fun (y : ZMod d) => (y.val : ℕ)) (fun (n : ℕ) => (n : ZMod d))
      · intro y _; simp [ZMod.val_lt]
      · intro n _; simp
      · intro y _; simp [ZMod.natCast_zmod_val]
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_range] at hn
        exact ZMod.val_cast_of_lt hn
      · intro y _; rfl
    rw [h]
    exact prim.geom_sum_eq_zero hd.out.one_lt

lemma omegaPow_sum {ι : Type} (s : Finset ι) (f : ι → ZMod d) :
    omegaPow (∑ j ∈ s, f j) = ∏ j ∈ s, omegaPow (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omegaPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, omegaPow_add, ih]

lemma dC_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.out.ne_zero

lemma sqrtinv_star : star ((Real.sqrt d)⁻¹ : ℂ) = ((Real.sqrt d)⁻¹ : ℂ) := by
  simp [Complex.star_def]

lemma sqrtinv_sq : ((Real.sqrt d)⁻¹ : ℂ) * ((Real.sqrt d)⁻¹ : ℂ) = ((d : ℂ))⁻¹ := by
  have h0 : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  push_cast; rfl

lemma fourier_orth (a b : ZMod d) :
    ∑ x : ZMod d, fourier d x a * star (fourier d x b) = if a = b then 1 else 0 := by
  have hterm : ∀ x : ZMod d, fourier d x a * star (fourier d x b) =
      ((d : ℂ))⁻¹ * omegaPow (x * (a - b)) := by
    intro x
    simp only [PDPCPolar.fourier, star_mul', omegaPow_star, sqrtinv_star]
    rw [show x * (a - b) = x * a + -(x * b) by ring, omegaPow_add, ← sqrtinv_sq]
    ring
  simp only [hterm, ← Finset.mul_sum, charsum]
  by_cases h : a = b
  · subst h; simp only [sub_self, if_true]; exact inv_mul_cancel₀ dC_ne
  · rw [if_neg (sub_ne_zero.mpr h), if_neg h, mul_zero]

lemma const_eq (n : ℕ) :
    ((Real.sqrt ((d : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt d)⁻¹ : ℂ) ^ n = ((d : ℂ) ^ n)⁻¹ := by
  have h0 : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
  have hs : Real.sqrt ((d : ℝ) ^ n) = (Real.sqrt d) ^ n := by
    rw [show ((d:ℝ) ^ n) = ((Real.sqrt d) ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt h0]]
    exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n)
  rw [hs]
  push_cast
  rw [← inv_pow, ← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  push_cast; rw [inv_pow]

section Site

variable {m : ℕ}

def piOp (M : Fin m → Matrix (ZMod d) (ZMod d) ℂ) : Matrix (Fin m → ZMod d) (Fin m → ZMod d) ℂ :=
  fun y a => ∏ t, M t (y t) (a t)

lemma siteOp_eq_piOp (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ) :
    siteOp S U = piOp (fun t => if S t then U else 1) := by
  ext y a
  unfold siteOp piOp
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases h : S t
  · simp [h]
  · simp [h, Matrix.one_apply]

lemma piOp_mul (M N : Fin m → Matrix (ZMod d) (ZMod d) ℂ) :
    piOp M * piOp N = piOp (fun t => M t * N t) := by
  ext y a
  simp only [Matrix.mul_apply, piOp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma siteOp_ext (S T : Fin m → Prop) [DecidablePred S] [DecidablePred T]
    (h : ∀ t, S t ↔ T t) (U : Matrix (ZMod d) (ZMod d) ℂ) : siteOp S U = siteOp T U := by
  ext y a
  unfold siteOp
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases hS : S t
  · have hT := (h t).1 hS
    simp [hS, hT]
  · have hT : ¬ T t := fun hT => hS ((h t).2 hT)
    simp [hS, hT]

lemma siteOp_apply' (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ)
    (y a : Fin m → ZMod d) :
    siteOp S U y a = if (∀ t, ¬ S t → a t = y t) then ∏ t : {t // S t}, U (y t.1) (a t.1) else 0 := by
  unfold siteOp
  split_ifs with h
  · rw [← Finset.prod_subtype (Finset.univ.filter S) (by simp) (fun t => U (y t) (a t)),
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases hS : S t
    · simp [hS]
    · simp [hS, h t hS]
  · push Not at h
    obtain ⟨t, hS, ht⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg hS, if_neg (Ne.symm ht)])

lemma siteOp_ne (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ)
    (y a : Fin m → ZMod d) (h : siteOp S U y a ≠ 0) : ∀ t, ¬ S t → a t = y t := by
  rw [siteOp_apply'] at h
  by_contra hc
  exact h (if_neg hc)

lemma siteOp_sum (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ)
    (y : Fin m → ZMod d) (g : (Fin m → ZMod d) → ℂ) :
    ∑ a, siteOp S U y a * g a = ∑ v : {t // S t} → ZMod d,
      (∏ t : {t // S t}, U (y t.1) (v t)) * g (fun t => if h : S t then v ⟨t, h⟩ else y t) := by
  rw [← (Equiv.piEquivPiSubtypeProd S (fun _ => ZMod d)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (fun t => y t.1)]
  · rw [siteOp_apply', if_pos]
    · congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, t.2]
    · intro t ht
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, ht]
  · intro v' _ hv'
    rw [siteOp_apply', if_neg, zero_mul]
    intro hc
    apply hv'
    funext t
    have := hc t.1 t.2
    simpa [Equiv.piEquivPiSubtypeProd_symm_apply, t.2] using this
  · simp

end Site

end L4

namespace E38Aux

section gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma msqrt_sa (A : Matrix ι ι ℂ) : IsSelfAdjoint (msqrt A) := cfc_predicate _ _

lemma msqrt_ct (A : Matrix ι ι ℂ) : (msqrt A)ᴴ = msqrt A := (msqrt_sa A).star_eq

lemma spec_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∀ x ∈ spectrum ℝ A, 0 ≤ x := by
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma msqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : msqrt A * msqrt A = A := by
  unfold msqrt
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  have hsa : IsSelfAdjoint A := hA.isHermitian
  conv_rhs => rw [← cfc_id' ℝ A hsa]
  apply cfc_congr
  intro x hx
  exact Real.mul_self_sqrt (spec_nonneg hA x hx)

/-- uniqueness of the positive square root -/
lemma msqrt_unique {A B : Matrix ι ι ℂ} (hB : B.PosSemidef) (hBA : B * B = A) : msqrt A = B := by
  subst hBA
  unfold msqrt
  have hsa : IsSelfAdjoint B := hB.isHermitian
  have h1 : B * B = cfc (fun x : ℝ => x * x) B := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) B, cfc_id' ℝ B hsa]
  rw [h1, ← cfc_comp Real.sqrt (fun x : ℝ => x * x) B]
  conv_rhs => rw [← cfc_id' ℝ B hsa]
  apply cfc_congr
  intro x hx
  simp only [Function.comp]
  exact Real.sqrt_mul_self (spec_nonneg hB x hx)

lemma trace_mul_psd_nonneg {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  have h1 : P * Q = msqrt P * (msqrt P * Q) := by rw [← mul_assoc, msqrt_mul_self hP]
  rw [h1, Matrix.trace_mul_comm]
  have hpsd : (msqrt P * Q * msqrt P).PosSemidef := by
    have := hQ.mul_mul_conjTranspose_same (msqrt P)
    rwa [msqrt_ct] at this
  have := hpsd.trace_nonneg
  have h2 := (Complex.le_def.mp this).1
  simpa using h2

end gen

lemma pd_psd {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) : (pureDens v).PosSemidef := by
  have : pureDens v = (Matrix.replicateRow Unit (star v))ᴴ * Matrix.replicateRow Unit (star v) := by
    ext i j
    simp [pureDens, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

section rank1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma r1_mul (v w x y : ι → ℂ) :
    vecMulVec v (star w) * vecMulVec x (star y) = (star w ⬝ᵥ x) • vecMulVec v (star y) := by
  rw [Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma r1_ct (v w : ι → ℂ) : (vecMulVec v (star w))ᴴ = vecMulVec w (star v) := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]

lemma pd_mul_self {v : ι → ℂ} (hv : IsUnitVec v) : pureDens v * pureDens v = pureDens v := by
  unfold pureDens
  rw [r1_mul]
  have : star v ⬝ᵥ v = 1 := hv
  rw [this, one_smul]

lemma pd_trace {v : ι → ℂ} (hv : IsUnitVec v) : (pureDens v).trace = 1 := by
  unfold pureDens
  rw [Matrix.trace_vecMulVec]
  have : star v ⬝ᵥ v = 1 := hv
  rw [dotProduct_comm]
  exact this

lemma msqrt_smul_pd {v : ι → ℂ} (hv : IsUnitVec v) (c : ℝ) (hc : 0 ≤ c) :
    msqrt ((c : ℂ) • pureDens v) = (Real.sqrt c : ℂ) • pureDens v := by
  apply msqrt_unique
  · exact (pd_psd v).smul (by exact_mod_cast Real.sqrt_nonneg c)
  · rw [smul_mul_smul_comm, pd_mul_self hv, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

lemma trNorm_r1 {v w : ι → ℂ} (hv : IsUnitVec v) (hw : IsUnitVec w) (z : ℂ) :
    trNorm (z • vecMulVec v (star w)) = ‖z‖ := by
  unfold trNorm
  have h1 : (z • vecMulVec v (star w))ᴴ * (z • vecMulVec v (star w)) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) • pureDens w := by
    rw [Matrix.conjTranspose_smul, r1_ct, smul_mul_smul_comm, r1_mul]
    have : star v ⬝ᵥ v = 1 := hv
    rw [this, one_smul]
    congr 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [h1, msqrt_smul_pd hw _ (by positivity), Real.sqrt_sq (norm_nonneg z), Matrix.trace_smul,
    pd_trace hw]
  simp

end rank1

end E38Aux

namespace T1

open E38Aux

section Vec

variable {ι : Type} [Fintype ι]

lemma braket_eq (φ ψ : ι → ℂ) : braket φ ψ = ∑ i, star (φ i) * ψ i := rfl

/-- The vector `φ` as an element of the Euclidean space. -/
noncomputable def toE (φ : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 φ

lemma inner_toE (φ ψ : ι → ℂ) : inner ℂ (toE φ) (toE ψ) = braket φ ψ := by
  simp only [toE, PiLp.inner_apply, braket_eq]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [RCLike.inner_apply, mul_comm]

lemma norm_toE_sq (φ : ι → ℂ) : ‖toE φ‖ ^ 2 = (braket φ φ).re := by
  rw [← inner_toE, ← @inner_self_eq_norm_sq ℂ]
  simp only [RCLike.re_to_complex]

/-- The angle (triangle) inequality used in the proof of Theorem 1. -/
lemma tri (a b c : ι → ℂ) (ha : braket a a = 1) (hb : braket b b = 1) (hc : braket c c = 1)
    (εX εZ : ℝ) (h1 : 1 - εX ≤ (braket a b).re) (h2 : 1 - εZ ≤ (braket b c).re) :
    1 - (Real.sqrt εX + Real.sqrt εZ) ^ 2 ≤ (braket a c).re := by
  have na : ‖toE a‖ = 1 := by
    have := norm_toE_sq a; rw [ha, Complex.one_re] at this
    nlinarith [norm_nonneg (toE a)]
  have nb : ‖toE b‖ = 1 := by
    have := norm_toE_sq b; rw [hb, Complex.one_re] at this
    nlinarith [norm_nonneg (toE b)]
  have nc : ‖toE c‖ = 1 := by
    have := norm_toE_sq c; rw [hc, Complex.one_re] at this
    nlinarith [norm_nonneg (toE c)]
  have hab : ‖toE a - toE b‖ ^ 2 = 2 - 2 * (braket a b).re := by
    rw [@norm_sub_sq ℂ, na, nb, inner_toE]; simp only [RCLike.re_to_complex]; ring
  have hbc : ‖toE b - toE c‖ ^ 2 = 2 - 2 * (braket b c).re := by
    rw [@norm_sub_sq ℂ, nb, nc, inner_toE]; simp only [RCLike.re_to_complex]; ring
  have hac : ‖toE a - toE c‖ ^ 2 = 2 - 2 * (braket a c).re := by
    rw [@norm_sub_sq ℂ, na, nc, inner_toE]; simp only [RCLike.re_to_complex]; ring
  have hX0 : 0 ≤ εX := by nlinarith [sq_nonneg ‖toE a - toE b‖]
  have hZ0 : 0 ≤ εZ := by nlinarith [sq_nonneg ‖toE b - toE c‖]
  have e1 : ‖toE a - toE b‖ ≤ Real.sqrt 2 * Real.sqrt εX := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.le_sqrt_of_sq_le
    linarith
  have e2 : ‖toE b - toE c‖ ≤ Real.sqrt 2 * Real.sqrt εZ := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.le_sqrt_of_sq_le
    linarith
  have e3 : ‖toE a - toE c‖ ≤ Real.sqrt 2 * (Real.sqrt εX + Real.sqrt εZ) := by
    have := norm_sub_le_norm_sub_add_norm_sub (toE a) (toE b) (toE c)
    linarith
  have e4 : ‖toE a - toE c‖ ^ 2 ≤ 2 * (Real.sqrt εX + Real.sqrt εZ) ^ 2 := by
    have h0 : 0 ≤ ‖toE a - toE c‖ := norm_nonneg _
    have := pow_le_pow_left₀ h0 e3 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at this
    exact this
  nlinarith

/-- Cauchy–Schwarz for finite sums. -/
lemma cs_sum (ξ z : ι → ℂ) :
    ‖∑ i, star (ξ i) * z i‖ ^ 2 ≤ (braket ξ ξ).re * (braket z z).re := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toE ξ) (toE z)
  rw [inner_toE, braket_eq] at h
  have h0 : 0 ≤ ‖∑ i, star (ξ i) * z i‖ := norm_nonneg _
  have := pow_le_pow_left₀ h0 h 2
  rw [mul_pow, norm_toE_sq, norm_toE_sq] at this
  exact this

lemma braket_self_re_nonneg (ψ : ι → ℂ) : 0 ≤ (braket ψ ψ).re := by
  rw [← norm_toE_sq]; positivity

end Vec

end T1

namespace T1

open E38Aux

section Fid

variable {κ Ω : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]

lemma msqrt_zero' : msqrt (0 : Matrix κ κ ℂ) = 0 :=
  msqrt_unique Matrix.PosSemidef.zero (by rw [Matrix.zero_mul])

lemma trNorm_zero' : trNorm (0 : Matrix κ κ ℂ) = 0 := by
  unfold trNorm
  rw [Matrix.conjTranspose_zero, Matrix.zero_mul, msqrt_zero', Matrix.trace_zero, Complex.zero_re]

lemma trNorm_vecMulVec (Φ w : κ → ℂ) (hΦ : IsUnitVec Φ) :
    trNorm (vecMulVec Φ (star w)) = Real.sqrt (braket w w).re := by
  set n := Real.sqrt (braket w w).re with hn
  have hww : braket w w = ((braket w w).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      rw [braket_eq, Complex.im_sum]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  have h0 := braket_self_re_nonneg w
  by_cases hz : n = 0
  · have hw0 : (braket w w).re = 0 := by
      rw [hn, Real.sqrt_eq_zero h0] at hz; exact hz
    have hw : w = 0 := by
      have : ‖toE w‖ = 0 := by
        have := norm_toE_sq w
        rw [hw0] at this
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have h2 : toE w = 0 := norm_eq_zero.mp this
      funext i
      have := congrArg (fun v : EuclideanSpace ℂ κ => v i) h2
      simpa [toE] using this
    rw [hz, hw, star_zero]
    have : vecMulVec Φ (0 : κ → ℂ) = 0 := by ext i j; simp [vecMulVec_apply]
    rw [this, trNorm_zero']
  · have hnpos : 0 < n := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    set wh : κ → ℂ := ((n : ℂ)⁻¹) • w with hwh
    have hwh_unit : IsUnitVec wh := by
      unfold IsUnitVec
      have e : star wh ⬝ᵥ wh = ((n : ℂ)⁻¹) * ((n : ℂ)⁻¹) * braket w w := by
        rw [hwh, braket_eq]
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, map_inv₀, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [e, hww]
      have hn2 : ((braket w w).re : ℂ) = (n : ℂ) * (n : ℂ) := by
        rw [← Complex.ofReal_mul, hn, Real.mul_self_sqrt h0]
      rw [hn2]
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hz
      field_simp
    have hvm : vecMulVec Φ (star w) = (n : ℂ) • vecMulVec Φ (star wh) := by
      ext i j
      simp only [vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul, hwh,
        Pi.smul_apply, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hz
      field_simp
    rw [hvm, trNorm_r1 hΦ hwh_unit, Complex.norm_real, Real.norm_of_nonneg hnpos.le]

/-- `F(|Φ⟩⟨Φ|, Tr_Ω |Ψ⟩⟨Ψ|) ≥ Re ⟨Φ ⊗ ξ | Ψ⟩` for unit `Φ` and `‖ξ‖ ≤ 1`. -/
lemma rootFid_ge (Φ : κ → ℂ) (hΦ : IsUnitVec Φ) (Ψ : κ → Ω → ℂ) (ξ : Ω → ℂ)
    (hξ : (braket ξ ξ).re ≤ 1) :
    (∑ u, ∑ w, star (Φ u) * star (ξ w) * Ψ u w).re ≤
      rootFid (pureDens Φ) (fun u u' => ∑ w, Ψ u w * star (Ψ u' w)) := by
  set M : Matrix κ Ω ℂ := Matrix.of Ψ with hM
  have hρeq : (fun u u' => ∑ w, Ψ u w * star (Ψ u' w) : Matrix κ κ ℂ) = M * Mᴴ := by
    ext u u'
    simp [hM, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hρeq]
  have hρ : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  set S := msqrt (M * Mᴴ) with hSdef
  have hSH : Sᴴ = S := msqrt_ct _
  have hSS : S * S = M * Mᴴ := msqrt_mul_self hρ
  unfold rootFid
  rw [msqrt_unique (pd_psd Φ) (pd_mul_self hΦ)]
  have hmul : pureDens Φ * S = vecMulVec Φ (star (S *ᵥ Φ)) := by
    ext i j
    simp only [pureDens, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, mulVec, dotProduct,
      star_sum, star_mul']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : star (S j k) = S k j := by
      have := congrFun (congrFun hSH k) j
      rw [Matrix.conjTranspose_apply] at this
      exact this
    rw [this]; ring
  rw [hmul, trNorm_vecMulVec _ _ hΦ]
  set z : Ω → ℂ := fun w => ∑ u, star (Φ u) * Ψ u w with hz
  have hX : (∑ u, ∑ w, star (Φ u) * star (ξ w) * Ψ u w) = ∑ w, star (ξ w) * z w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [hz, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  have hzv : z = star Φ ᵥ* M := by
    funext w
    simp [hz, vecMul, dotProduct, hM]
  have hzz : braket (S *ᵥ Φ) (S *ᵥ Φ) = braket z z := by
    have e1 : braket (S *ᵥ Φ) (S *ᵥ Φ) = star Φ ⬝ᵥ ((S * S) *ᵥ Φ) := by
      unfold braket
      rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hSH]
    rw [e1, hSS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, dotProduct_comm]
    unfold braket
    rw [hzv, Matrix.star_vecMul, star_star]
  rw [hX, hzz]
  have hcs := cs_sum ξ z
  have hz0 := braket_self_re_nonneg z
  have hξ0 := braket_self_re_nonneg ξ
  have h1 : ‖∑ w, star (ξ w) * z w‖ ^ 2 ≤ (braket z z).re := by
    calc _ ≤ (braket ξ ξ).re * (braket z z).re := hcs
      _ ≤ 1 * (braket z z).re := mul_le_mul_of_nonneg_right hξ hz0
      _ = _ := one_mul _
  have h2 : ‖∑ w, star (ξ w) * z w‖ ≤ Real.sqrt (braket z z).re :=
    Real.le_sqrt_of_sq_le h1
  exact (Complex.re_le_norm _).trans h2

end Fid

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Isom

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

lemma isom_mulVec [DecidableEq ι] (K : Matrix ι' ι ℂ) (hK : Kᴴ * K = 1) (ψ φ : ι → ℂ) :
    braket (K *ᵥ ψ) (K *ᵥ φ) = braket ψ φ := by
  unfold braket
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hK,
    Matrix.one_mulVec]

lemma isom_equiv (e : ι' ≃ ι) (ψ φ : ι → ℂ) :
    braket (fun i => ψ (e i)) (fun i => φ (e i)) = braket ψ φ := by
  unfold braket
  simp only [dotProduct, Pi.star_apply]
  exact Equiv.sum_comp e (fun i => star (ψ i) * φ i)

lemma isom_phase (c : ι → ℂ) (hc : ∀ i, star (c i) * c i = 1) (ψ φ : ι → ℂ) :
    braket (fun i => c i * ψ i) (fun i => c i * φ i) = braket ψ φ := by
  unfold braket
  simp only [dotProduct, Pi.star_apply, star_mul']
  refine Finset.sum_congr rfl (fun i _ => ?_)
  calc star (c i) * star (ψ i) * (c i * φ i) = (star (c i) * c i) * (star (ψ i) * φ i) := by ring
    _ = _ := by rw [hc i, one_mul]

end Isom

section Kron

variable {α R : Type} [Fintype α] [DecidableEq α] [Fintype R] [DecidableEq R]

lemma aOp_eq (M : Matrix α α ℂ) (ψ : α × R → ℂ) :
    (fun x : α × R => ∑ a'', M x.1 a'' * ψ (a'', x.2)) = (M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ := by
  funext x
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl (fun a'' _ => ?_)
  rw [Finset.sum_eq_single x.2]
  · simp
  · intro r _ hr; simp [Ne.symm hr]
  · simp

lemma kron_unitary (M : Matrix α α ℂ) (hM : Mᴴ * M = 1) :
    (M ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (M ⊗ₖ (1 : Matrix R R ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, hM,
    Matrix.mul_one, Matrix.one_kronecker_one]

lemma aOp_isom (M : Matrix α α ℂ) (hM : Mᴴ * M = 1) (ψ φ : α × R → ℂ) :
    braket (fun x : α × R => ∑ a'', M x.1 a'' * ψ (a'', x.2))
      (fun x : α × R => ∑ a'', M x.1 a'' * φ (a'', x.2)) = braket ψ φ := by
  rw [aOp_eq, aOp_eq]
  exact isom_mulVec _ (kron_unitary M hM) ψ φ

/-- Adjoint of `M ⊗ 1` acting on the first factor. -/
lemma aOp_adj (M : Matrix α α ℂ) (ψ φ : α × R → ℂ) :
    braket ψ (fun x : α × R => ∑ a'', M x.1 a'' * φ (a'', x.2)) =
      braket (fun x : α × R => ∑ a'', Mᴴ x.1 a'' * ψ (a'', x.2)) φ := by
  rw [aOp_eq, aOp_eq]
  unfold braket
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_kronecker,
    conjTranspose_one, Matrix.conjTranspose_conjTranspose]

end Kron

section Four

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ}

lemma fourier_ct_mul : (PDPCPolar.fourier d)ᴴ * PDPCPolar.fourier d = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  have := fourier_orth (d := d) b a
  have e : (if a = b then (1 : ℂ) else 0) = if b = a then 1 else 0 := by
    by_cases h : a = b <;> simp [h, eq_comm]
  rw [e, ← this]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma fourier_mul_ct : PDPCPolar.fourier d * (PDPCPolar.fourier d)ᴴ = 1 := by
  have h := fourier_ct_mul (d := d)
  exact mul_eq_one_comm.mp h

lemma piOp_ct (M : Fin m → Matrix (ZMod d) (ZMod d) ℂ) :
    (piOp M)ᴴ = piOp (fun t => (M t)ᴴ) := by
  ext y a
  simp only [Matrix.conjTranspose_apply, piOp, star_prod]

lemma piOp_one : piOp (fun _ : Fin m => (1 : Matrix (ZMod d) (ZMod d) ℂ)) = 1 := by
  ext y a
  simp only [piOp, Matrix.one_apply]
  by_cases h : y = a
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, y t ≠ a t := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma siteOp_ct (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ) :
    (siteOp S U)ᴴ = siteOp S Uᴴ := by
  rw [siteOp_eq_piOp, siteOp_eq_piOp, piOp_ct]
  congr 1; funext t
  by_cases h : S t <;> simp [h]

lemma siteOp_unitary (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ)
    (hU : Uᴴ * U = 1) : (siteOp S U)ᴴ * siteOp S U = 1 := by
  rw [siteOp_eq_piOp, piOp_ct, piOp_mul]
  have : (fun t => (if S t then U else 1)ᴴ * (if S t then U else 1)) =
      fun _ : Fin m => (1 : Matrix (ZMod d) (ZMod d) ℂ) := by
    funext t; by_cases h : S t <;> simp [h, hU]
  rw [this, piOp_one]

lemma siteOp_F_unitary (S : Fin m → Prop) [DecidablePred S] :
    (siteOp S (PDPCPolar.fourier d))ᴴ * siteOp S (PDPCPolar.fourier d) = 1 :=
  siteOp_unitary S _ (fourier_ct_mul (d := d))

lemma siteOp_Fct_unitary (S : Fin m → Prop) [DecidablePred S] :
    (siteOp S (PDPCPolar.fourier d)ᴴ)ᴴ * siteOp S (PDPCPolar.fourier d)ᴴ = 1 := by
  apply siteOp_unitary
  rw [Matrix.conjTranspose_conjTranspose]; exact fourier_mul_ct (d := d)

end Four

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Circ

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

/-- The coherent implementation `U_Γ` of `Γ` (20), as in `psi3b`. -/
noncomputable def ucore (C : EACSSCode d m)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (ψ : (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) → ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) → ℂ :=
  fun x => ∑ a'' : Fin m → ZMod d, ∑ b'' : Fin m → β,
    msqrt (gammaBar C Γ' x.2.2.2.2 (C.synX x.1)) (x.2.2.2.1, x.2.1) (a'', b'') *
      ψ (x.1, b'', x.2.2.1, a'')

lemma gammaBar_sum (C : EACSSCode d m)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (hΓ : ∀ y, IsPOVM fun x => Γ' x y) (y : C.XIdx → ZMod d) :
    ∑ r, gammaBar C Γ' r y = 1 := by
  unfold gammaBar
  rw [Finset.sum_fiberwise Finset.univ (fun x => C.fbar x) (fun x => Γ' x y)]
  exact (hΓ y).2

lemma gammaBar_psd (C : EACSSCode d m)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (hΓ : ∀ y, IsPOVM fun x => Γ' x y) (r : C.BarIdx → ZMod d) (y : C.XIdx → ZMod d) :
    (gammaBar C Γ' r y).PosSemidef := by
  unfold gammaBar
  exact Matrix.posSemidef_sum _ (fun x _ => (hΓ y).1 x)

/-- A block isometry: `∑_r ‖K_r v‖² = ‖v‖²` when `∑_r K_r† K_r = I`. -/
lemma block_isom {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (K : κ → Matrix ι ι ℂ)
    (hK : ∑ r, (K r)ᴴ * K r = 1) (v w : ι → ℂ) :
    ∑ r, braket (K r *ᵥ v) (K r *ᵥ w) = braket v w := by
  have e : ∀ r, braket (K r *ᵥ v) (K r *ᵥ w) = star v ⬝ᵥ (((K r)ᴴ * K r) *ᵥ w) := by
    intro r
    unfold braket
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp only [e]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, hK, Matrix.one_mulVec]
  rfl

lemma ucore_isom (C : EACSSCode d m)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (hΓ : ∀ y, IsPOVM fun x => Γ' x y)
    (ψ φ : (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) → ℂ) :
    braket (ucore C Γ' ψ) (ucore C Γ' φ) = braket ψ φ := by
  set K : (Fin m → ZMod d) → (C.BarIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ :=
    fun a r => msqrt (gammaBar C Γ' r (C.synX a)) with hK
  have hKK : ∀ a, ∑ r, (K a r)ᴴ * K a r = 1 := by
    intro a
    simp only [hK, msqrt_ct]
    rw [← gammaBar_sum C Γ' hΓ (C.synX a)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    exact msqrt_mul_self (gammaBar_psd C Γ' hΓ r _)
  set vψ : (Fin m → ZMod d) → (Fin m → E) → (Fin m → ZMod d) × (Fin m → β) → ℂ :=
    fun a e q => ψ (a, q.2, e, q.1) with hvψ
  set vφ : (Fin m → ZMod d) → (Fin m → E) → (Fin m → ZMod d) × (Fin m → β) → ℂ :=
    fun a e q => φ (a, q.2, e, q.1) with hvφ
  have hu : ∀ (χ : (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) → ℂ) a b e a' r,
      ucore C Γ' χ (a, b, e, a', r) = (K a r *ᵥ (fun q => χ (a, q.2, e, q.1))) (a', b) := by
    intro χ a b e a' r
    simp only [ucore, hK, mulVec, dotProduct, Fintype.sum_prod_type]
  -- reorganize the sums
  have lhs : braket (ucore C Γ' ψ) (ucore C Γ' φ) =
      ∑ a, ∑ e, ∑ r, braket (K a r *ᵥ vψ a e) (K a r *ᵥ vφ a e) := by
    unfold braket
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, hu]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    -- ∑ b, ∑ a', ∑ r  vs  ∑ r, ∑ a', ∑ b
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := C.BarIdx → ZMod d)]
    rw [Finset.sum_comm]
  have rhs : braket ψ φ = ∑ a, ∑ e, braket (vψ a e) (vφ a e) := by
    unfold braket
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, hvψ, hvφ]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_comm]
  rw [lhs, rhs]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun e _ => ?_))
  exact block_isom (K a) (hKK a) _ _

end Circ

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Circ2

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

/-- `a ↦ H⁻¹ a` as an equivalence. -/
noncomputable def hEquiv (C : EACSSCode d m) (hH : IsUnit C.H.det) :
    (Fin m → ZMod d) ≃ (Fin m → ZMod d) where
  toFun a := C.H⁻¹ *ᵥ a
  invFun k := C.H *ᵥ k
  left_inv a := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C.H hH, Matrix.one_mulVec]
  right_inv k := by
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C.H hH, Matrix.one_mulVec]

lemma omegaPow_unit (z : ZMod d) : star (omegaPow z) * omegaPow z = 1 := by
  rw [omegaPow_star, omegaPow_neg]

/-- The final unitary `W` of the scheme, as in `Psi`. -/
noncomputable def Wop (C : EACSSCode d m)
    (ψ : (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) →
      ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) → ℂ :=
  fun x => ∑ a'' : Fin m → ZMod d, siteOp C.inBar (PDPCPolar.fourier d)ᴴ x.1 a'' *
    (omegaPow (∑ i : C.BarIdx, x.2.2.2.2 i * x.2.2.2.1 i.1) *
      ψ (a'', x.2.1, x.2.2.1, C.H⁻¹ *ᵥ x.2.2.2.1, x.2.2.2.2))

lemma Wop_isom (C : EACSSCode d m) (hH : IsUnit C.H.det)
    (ψ φ : (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) ×
      (C.BarIdx → ZMod d) → ℂ) :
    braket (Wop C ψ) (Wop C φ) = braket ψ φ := by
  classical
  set ph : (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) → ℂ :=
    fun y => omegaPow (∑ i : C.BarIdx, y.2.2.2 i * y.2.2.1 i.1) with hph
  set e : ((Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) ×
      (C.BarIdx → ZMod d)) ≃ ((Fin m → ZMod d) × (Fin m → β) × (Fin m → E) ×
      (Fin m → ZMod d) × (C.BarIdx → ZMod d)) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (hEquiv C hH) (Equiv.refl _)))) with he
  have hW : ∀ χ : (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) ×
      (C.BarIdx → ZMod d) → ℂ, Wop C χ = fun x => ∑ a'', siteOp C.inBar (PDPCPolar.fourier d)ᴴ x.1 a'' *
        (fun z : (Fin m → ZMod d) × ((Fin m → β) × (Fin m → E) × (Fin m → ZMod d) ×
          (C.BarIdx → ZMod d)) => ph z.2 * χ (e z)) (a'', x.2) := by
    intro χ; rfl
  have h1 := aOp_isom (α := Fin m → ZMod d)
    (R := (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d))
    (siteOp C.inBar (PDPCPolar.fourier d)ᴴ) (siteOp_Fct_unitary _)
    (fun z => ph z.2 * ψ (e z)) (fun z => ph z.2 * φ (e z))
  have h2 := isom_phase (fun z : (Fin m → ZMod d) × ((Fin m → β) × (Fin m → E) ×
    (Fin m → ZMod d) × (C.BarIdx → ZMod d)) => ph z.2) (fun z => omegaPow_unit _)
    (fun z => ψ (e z)) (fun z => φ (e z))
  rw [hW, hW]
  exact h1.trans (h2.trans (isom_equiv e ψ φ))

end Circ2

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Sqrt

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `√Λ ≥ Λ` for `0 ≤ Λ ≤ 1`. -/
lemma msqrt_sub_psd {Λ : Matrix ι ι ℂ} (h0 : Λ.PosSemidef) (h1 : (1 - Λ).PosSemidef) :
    (msqrt Λ - Λ).PosSemidef := by
  have hA : Λ.IsHermitian := h0.1
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set ev := hA.eigenvalues with hev
  have e2 : Λ = U * diagonal (fun i => (ev i : ℂ)) * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have e1 : msqrt Λ = U * diagonal (fun i => (Real.sqrt (ev i) : ℂ)) * star U := by
    unfold msqrt
    rw [hA.cfc_eq Real.sqrt]
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hev0 : ∀ i, 0 ≤ ev i := fun i => h0.eigenvalues_nonneg i
  have hev1 : ∀ i, ev i ≤ 1 := by
    intro i
    have h := hA.eigenvalues_eq i
    set v := hA.eigenvectorBasis i with hv
    have hvv : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
      have := congrFun (congrFun hU1 i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      rw [← this]
      simp only [dotProduct, Pi.star_apply, Matrix.star_apply, hU,
        Matrix.IsHermitian.eigenvectorUnitary_apply, hv]
    have h2 := h1.dotProduct_mulVec_nonneg v.ofLp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hvv] at h2
    have h3 := (Complex.nonneg_iff.mp h2).1
    rw [Complex.sub_re, Complex.one_re] at h3
    have h4 : ev i = (star v.ofLp ⬝ᵥ Λ *ᵥ v.ofLp).re := by
      rw [hev, h]; simp only [RCLike.re_to_complex]
    linarith
  have e : msqrt Λ - Λ = U * diagonal (fun i => ((Real.sqrt (ev i) - ev i : ℝ) : ℂ)) * star U := by
    have : U * diagonal (fun i => ((Real.sqrt (ev i) - ev i : ℝ) : ℂ)) * star U =
        U * diagonal (fun i => (Real.sqrt (ev i) : ℂ)) * star U -
          U * diagonal (fun i => (ev i : ℂ)) * star U := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      congr 3
      funext i; push_cast; ring
    rw [this, ← e1, ← e2]
  rw [e, Matrix.star_eq_conjTranspose]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  simp only [Pi.zero_apply]
  have : ev i ≤ Real.sqrt (ev i) := by
    have h0' := hev0 i
    have h1' := hev1 i
    have hs0 := Real.sqrt_nonneg (ev i)
    have hs1 : Real.sqrt (ev i) ≤ 1 := Real.sqrt_le_one.mpr h1'
    calc ev i = Real.sqrt (ev i) * Real.sqrt (ev i) := (Real.mul_self_sqrt h0').symm
      _ ≤ Real.sqrt (ev i) * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = Real.sqrt (ev i) := mul_one _
  exact_mod_cast (sub_nonneg.mpr this)

/-- `Re⟨s|Λ|s⟩ ≤ Re⟨s|√Λ|s⟩` for `0 ≤ Λ ≤ 1`. -/
lemma re_le_sqrt {Λ : Matrix ι ι ℂ} (h0 : Λ.PosSemidef) (h1 : (1 - Λ).PosSemidef) (s : ι → ℂ) :
    (star s ⬝ᵥ (Λ *ᵥ s)).re ≤ (star s ⬝ᵥ (msqrt Λ *ᵥ s)).re := by
  have h := (msqrt_sub_psd h0 h1).dotProduct_mulVec_nonneg s
  rw [Matrix.sub_mulVec, dotProduct_sub] at h
  have := (Complex.nonneg_iff.mp h).1
  rw [Complex.sub_re] at this
  linarith

/-- POVM elements lie below the identity. -/
lemma povm_le_one {κ : Type} [Fintype κ] [DecidableEq κ] {M : κ → Matrix ι ι ℂ} (hM : IsPOVM M) (k : κ) :
    (1 - M k).PosSemidef := by
  have : 1 - M k = ∑ j ∈ Finset.univ.erase k, M j := by
    rw [← hM.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_left]
  rw [this]
  exact Matrix.posSemidef_sum _ (fun j _ => hM.1 j)

end Sqrt

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Ideal1

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

/-- `(Fin m → A × B × E) ≃ (Fin m → A) × (Fin m → B) × (Fin m → E)`. -/
def triEquiv : (Fin m → ZMod d × β × E) ≃ (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) where
  toFun f := (fun t => (f t).1, fun t => (f t).2.1, fun t => (f t).2.2)
  invFun g := fun t => (g.1 t, g.2.1 t, g.2.2 t)
  left_inv f := rfl
  right_inv g := rfl

lemma sigmaPow_norm (σ : ZMod d × β × E → ℂ) (hσ : IsUnitVec σ) :
    braket (sigmaPow (m := m) σ) (sigmaPow σ) = 1 := by
  unfold braket
  simp only [dotProduct, Pi.star_apply, sigmaPow, star_prod, ← Finset.prod_mul_distrib]
  rw [← Equiv.sum_comp (triEquiv (d := d) (m := m) (β := β) (E := E))]
  simp only [triEquiv, Equiv.coe_fn_mk]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (y : ZMod d × β × E) => star (σ y) * σ y)]
  have h1 : ∑ y : ZMod d × β × E, star (σ y) * σ y = 1 := hσ
  simp only [h1, Finset.prod_const_one]

/-- The ideal state `|ψ′₂⟩ = ∑_k √p_k |Hk⟩|ϕ(k)⟩|k⟩` (26). -/
noncomputable def psi2i (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) → ℂ :=
  fun x => if x.2.2.2 = C.H⁻¹ *ᵥ x.1 then psi1 C σ (x.1, x.2.1, x.2.2.1) else 0

lemma psi1_norm (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (hσ : IsUnitVec σ) : braket (psi1 C σ) (psi1 C σ) = 1 := by
  have := isom_equiv (Equiv.prodCongr (hEquiv C hH)
    (Equiv.refl ((Fin m → β) × (Fin m → E)))) (sigmaPow (m := m) σ) (sigmaPow σ)
  rw [sigmaPow_norm σ hσ] at this
  exact this

lemma psi2i_norm (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (hσ : IsUnitVec σ) : braket (psi2i C σ) (psi2i C σ) = 1 := by
  rw [← psi1_norm C hH σ hσ]
  unfold braket
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, psi2i]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun e _ => ?_)))
  rw [Finset.sum_eq_single (C.H⁻¹ *ᵥ a)]
  · simp
  · intro a' _ ha'; simp [ha']
  · simp

lemma psi2_norm (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (hσ : IsUnitVec σ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (hΛ : ∀ y, IsPOVM fun z => Λ z y) : braket (psi2 C σ Λ) (psi2 C σ Λ) = 1 := by
  rw [← psi1_norm C hH σ hσ]
  set K : (Fin m → ZMod d) → (Fin m → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ :=
    fun a a' => msqrt (Λ a' (C.synZ a)) with hK
  have hKK : ∀ a, ∑ a', (K a a')ᴴ * K a a' = 1 := by
    intro a
    simp only [hK, msqrt_ct]
    rw [← (hΛ (C.synZ a)).2]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    exact msqrt_mul_self ((hΛ (C.synZ a)).1 a')
  set v : (Fin m → ZMod d) → (Fin m → E) → (Fin m → β) → ℂ :=
    fun a e b => psi1 C σ (a, b, e) with hv
  have lhs : braket (psi2 C σ Λ) (psi2 C σ Λ) =
      ∑ a, ∑ e, ∑ a', braket (K a a' *ᵥ v a e) (K a a' *ᵥ v a e) := by
    unfold braket
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_comm]
    rfl
  have rhs : braket (psi1 C σ) (psi1 C σ) = ∑ a, ∑ e, braket (v a e) (v a e) := by
    unfold braket
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, hv]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
  rw [lhs, rhs]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun e _ => ?_))
  exact block_isom (K a) (hKK a) _ _

end Ideal1

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Gentle1

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

lemma Hinv_H (C : EACSSCode d m) (hH : IsUnit C.H.det) (k : Fin m → ZMod d) :
    C.H⁻¹ *ᵥ (C.H *ᵥ k) = k := (hEquiv C hH).right_inv k

lemma H_Hinv (C : EACSSCode d m) (hH : IsUnit C.H.det) (a : Fin m → ZMod d) :
    C.H *ᵥ (C.H⁻¹ *ᵥ a) = a := (hEquiv C hH).left_inv a

/-- Coherent gentle measurement for `U_Λ` (Lemma 1 for (18)): `Re⟨ψ′₂|ψ₂⟩ ≥ 1 − ε_Z`. -/
lemma gentle1 (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (hΛ : ∀ y, IsPOVM fun z => Λ z y) :
    succZ C σ Λ ≤ (braket (psi2i C σ) (psi2 C σ Λ)).re := by
  set s : (Fin m → ZMod d) → (Fin m → E) → (Fin m → β) → ℂ :=
    fun k e b => sigmaPow σ (k, b, e) with hs
  have hsucc : succZ C σ Λ = (∑ k, ∑ e, star (s k e) ⬝ᵥ (Λ k (C.HZ k) *ᵥ s k e)).re := by
    unfold succZ sigmaABPow traceOutE
    congr 1
    refine Finset.sum_congr rfl (fun z _ => ?_)
    calc ∑ b, ∑ b', Λ z (C.HZ z) b b' *
          ∑ e, sigmaPow σ (z, b', e) * star (sigmaPow σ (z, b, e))
        = ∑ b, ∑ e, ∑ b', Λ z (C.HZ z) b b' *
          (sigmaPow σ (z, b', e) * star (sigmaPow σ (z, b, e))) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ e, ∑ b, ∑ b', Λ z (C.HZ z) b b' *
          (sigmaPow σ (z, b', e) * star (sigmaPow σ (z, b, e))) := Finset.sum_comm
      _ = ∑ e, star (s z e) ⬝ᵥ (Λ z (C.HZ z) *ᵥ s z e) := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          simp only [dotProduct, mulVec, Pi.star_apply, hs, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
          ring
  have hbr : braket (psi2i C σ) (psi2 C σ Λ) =
      ∑ k, ∑ e, star (s k e) ⬝ᵥ (msqrt (Λ k (C.HZ k)) *ᵥ s k e) := by
    unfold braket
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, psi2i]
    have h1 : ∀ a b e, ∑ a', star (if a' = C.H⁻¹ *ᵥ a then psi1 C σ (a, b, e) else 0) *
        psi2 C σ Λ (a, b, e, a') = star (psi1 C σ (a, b, e)) * psi2 C σ Λ (a, b, e, C.H⁻¹ *ᵥ a) := by
      intro a b e
      rw [Finset.sum_eq_single (C.H⁻¹ *ᵥ a)]
      · simp
      · intro a' _ ha'; simp [ha']
      · simp
    simp only [h1]
    rw [← Equiv.sum_comp (hEquiv C hH).symm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hk : (hEquiv C hH).symm k = C.H *ᵥ k := rfl
    rw [hk, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [psi2, psi1, Hinv_H C hH, hs, mulVec, dotProduct]
    rfl
  rw [hsucc, hbr, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum (fun e _ => ?_)
  exact re_le_sqrt ((hΛ (C.HZ k)).1 k) (povm_le_one (hΛ (C.HZ k)) k) (s k e)

end Gentle1

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Fourier

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

lemma sqrtd_mul : ((Real.sqrt d)⁻¹ : ℂ) * (Real.sqrt d : ℂ) = 1 := by
  have h : (Real.sqrt d : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd.out.pos)
    exact_mod_cast this.ne'
  push_cast
  exact inv_mul_cancel₀ h

lemma cm_eq (n : ℕ) : ((Real.sqrt ((d : ℝ) ^ n))⁻¹ : ℂ) = ∏ _t : Fin n, ((Real.sqrt d)⁻¹ : ℂ) := by
  have h0 : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
  have hs : Real.sqrt ((d : ℝ) ^ n) = (Real.sqrt d) ^ n := by
    rw [show ((d:ℝ) ^ n) = ((Real.sqrt d) ^ n) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt h0]]
    exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n)
  rw [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [inv_pow]

lemma site_sum (a c : ZMod d) :
    ∑ y, PDPCPolar.fourier d a y * omegaPow (-(y * c)) =
      (Real.sqrt d : ℂ) * (if a = c then 1 else 0) := by
  have hterm : ∀ y : ZMod d, PDPCPolar.fourier d a y * omegaPow (-(y * c)) =
      ((Real.sqrt d)⁻¹ : ℂ) * omegaPow (y * (a - c)) := by
    intro y
    simp only [PDPCPolar.fourier]
    rw [show y * (a - c) = a * y + -(y * c) by ring, omegaPow_add]
    ring
  simp only [hterm, ← Finset.mul_sum, charsum]
  have hd2 : ((d : ℂ)) = (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]; push_cast; rfl
  by_cases h : a = c
  · subst h
    simp only [sub_self, if_true, mul_one]
    rw [hd2, ← mul_assoc, sqrtd_mul, one_mul]
  · rw [if_neg (sub_ne_zero.mpr h), if_neg h]; ring

lemma omegaPow_neg_dot (v c : Fin m → ZMod d) :
    omegaPow (-(dotF v c)) = ∏ t, omegaPow (-(v t * c t)) := by
  unfold dotF
  rw [← Finset.sum_neg_distrib, omegaPow_sum]

/-- The Fourier identity behind (27)–(29), on the `X`-sites. -/
lemma fourier_id (C : EACSSCode d m) (a c : Fin m → ZMod d) :
    siteOp C.inX (PDPCPolar.fourier d)ᴴ a c =
      ((Real.sqrt ((d : ℝ) ^ m))⁻¹ : ℂ) * ∑ v, siteOp (fun t => ¬ C.inX t)
        (PDPCPolar.fourier d) a v * omegaPow (-(dotF v c)) := by
  have e1 : ∀ v : Fin m → ZMod d, siteOp (fun t => ¬ C.inX t) (PDPCPolar.fourier d) a v *
      omegaPow (-(dotF v c)) = ∏ t, ((if ¬ C.inX t then PDPCPolar.fourier d (a t) (v t)
        else if a t = v t then 1 else 0) * omegaPow (-(v t * c t))) := by
    intro v
    rw [omegaPow_neg_dot, siteOp, ← Finset.prod_mul_distrib]
  simp only [e1]
  rw [← Fintype.prod_sum (fun t y => (if ¬ C.inX t then PDPCPolar.fourier d (a t) y
    else if a t = y then 1 else 0) * omegaPow (-(y * c t)))]
  rw [cm_eq, ← Finset.prod_mul_distrib, siteOp]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  by_cases hX : C.inX t
  · rw [if_pos hX]
    simp only [hX, not_true_eq_false, if_false]
    rw [Finset.sum_eq_single (a t)]
    · simp only [if_true, one_mul, Matrix.conjTranspose_apply, PDPCPolar.fourier, star_mul',
        omegaPow_star, sqrtinv_star]
      rw [mul_comm (c t) (a t)]
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  · rw [if_neg hX]
    simp only [hX, not_false_eq_true, if_true]
    rw [site_sum, ← mul_assoc, sqrtd_mul, one_mul]

/-- `F_X† |ψ′₂⟩` in the Fourier-conjugate form (29). -/
noncomputable def alpha (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) → ℂ :=
  fun x => ((Real.sqrt ((d : ℝ) ^ m))⁻¹ : ℂ) * ∑ v, siteOp (fun t => ¬ C.inX t)
    (PDPCPolar.fourier d) x.1 v * omegaPow (-(dotF v (C.H *ᵥ x.2.2.2))) *
      sigmaPow σ (x.2.2.2, x.2.1, x.2.2.1)

lemma aOp_psi2i (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ) :
    (fun x : (Fin m → ZMod d) × ((Fin m → β) × (Fin m → E) × (Fin m → ZMod d)) =>
      ∑ a'', siteOp C.inX (PDPCPolar.fourier d)ᴴ x.1 a'' * psi2i C σ (a'', x.2)) =
      alpha C σ := by
  funext x
  obtain ⟨a, b, e, a'⟩ := x
  simp only [psi2i]
  rw [Finset.sum_eq_single (C.H *ᵥ a')]
  · rw [if_pos (Hinv_H C hH a').symm, fourier_id C a (C.H *ᵥ a')]
    simp only [alpha, psi1, Hinv_H C hH, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  · intro a'' _ ha''
    rw [if_neg, mul_zero]
    intro h
    apply ha''
    rw [h, H_Hinv C hH]
  · simp

end Fourier

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Orth

lemma orth_expand {α ρ V : Type} [Fintype α] [Fintype ρ] [Fintype V] [DecidableEq V]
    (A : V → α → ℂ) (hA : ∀ v v', ∑ a, star (A v a) * A v' a = if v = v' then 1 else 0)
    (f g : V → ρ → ℂ) :
    braket (fun x : α × ρ => ∑ v, A v x.1 * f v x.2) (fun x : α × ρ => ∑ v, A v x.1 * g v x.2) =
      ∑ v, braket (f v) (g v) := by
  unfold braket
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  have e : ∀ (p : α × ρ) (v v' : V), star (A v p.1) * star (f v p.2) * (A v' p.1 * g v' p.2) =
      (star (A v p.1) * A v' p.1) * (star (f v p.2) * g v' p.2) := by
    intro p v v'; ring
  simp only [e]
  calc ∑ p : α × ρ, ∑ v', ∑ v, (star (A v p.1) * A v' p.1) * (star (f v p.2) * g v' p.2)
      = ∑ p : α × ρ, ∑ w : V × V, (star (A w.2 p.1) * A w.1 p.1) * (star (f w.2 p.2) * g w.1 p.2) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ w : V × V, ∑ p : α × ρ, (star (A w.2 p.1) * A w.1 p.1) * (star (f w.2 p.2) * g w.1 p.2) :=
        Finset.sum_comm
    _ = ∑ v', ∑ v, (∑ a, star (A v a) * A v' a) * (∑ y, star (f v y) * g v' y) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ = ∑ v', ∑ y, star (f v' y) * g v' y := by
        refine Finset.sum_congr rfl (fun v' _ => ?_)
        simp only [hA]
        rw [Finset.sum_eq_single v']
        · simp
        · intro v _ hv; simp [hv]
        · simp

end Orth

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Gam

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

/-- `|(Gx)_X⟩ ⊗ F|(Gx)_{X^c}⟩` with `v = Gx`: the vectors `F_{X^c} |v⟩`. -/
noncomputable def Av (C : EACSSCode d m) (v a : Fin m → ZMod d) : ℂ :=
  siteOp (fun t => ¬ C.inX t) (PDPCPolar.fourier d) a v

lemma Av_orth (C : EACSSCode d m) (v v' : Fin m → ZMod d) :
    ∑ a, star (Av C v a) * Av C v' a = if v = v' then 1 else 0 := by
  have h := congrFun (congrFun (siteOp_F_unitary (d := d) (fun t => ¬ C.inX t)) v) v'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Matrix.conjTranspose_apply] at h
  exact h

lemma Av_ne (C : EACSSCode d m) {v a : Fin m → ZMod d} (h : Av C v a ≠ 0) :
    C.synX a = C.synX v := by
  have := siteOp_ne (fun t => ¬ C.inX t) (PDPCPolar.fourier d) a v h
  funext i
  exact (this i.1 (not_not.mpr i.2)).symm

/-- `Z^{-x} |σ⟩^{⊗m}` on `A′BE`, with `x = Hᵀ v`: entries `ω^{-v·(Ha′)} σ^{⊗m}(a′, b, e)`. -/
noncomputable def wv (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ) (v : Fin m → ZMod d)
    (y : (Fin m → β) × (Fin m → E) × (Fin m → ZMod d)) : ℂ :=
  omegaPow (-(dotF v (C.H *ᵥ y.2.2))) * sigmaPow σ (y.2.2, y.1, y.2.1)

/-- The normalization `d^{-m/2}`. -/
noncomputable def cm (d m : ℕ) : ℂ := ((Real.sqrt ((d : ℝ) ^ m))⁻¹ : ℂ)

lemma alpha_orth (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ) :
    alpha C σ = fun x => ∑ v, Av C v x.1 * (cm d m * wv C σ v x.2) := by
  funext x
  simp only [alpha, Av, cm, wv, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  ring

/-- The ideal state after `U_Γ` (31), in the frame of `U_Γ` (before the final `F` on `X`). -/
noncomputable def gam (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) → ℂ :=
  fun x => ∑ v, Av C v x.1 * (cm d m * (wv C σ v (x.2.1, x.2.2.1, x.2.2.2.1) *
    (if x.2.2.2.2 = (fun i => v i.1) then 1 else 0)))

/-- `U_Γ` applied to `F_X† |ψ′₂⟩`. -/
noncomputable def uv (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (v : Fin m → ZMod d) (y : (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d)) :
    ℂ :=
  cm d m * ∑ a'' : Fin m → ZMod d, ∑ b'' : Fin m → β,
    msqrt (gammaBar C Γ' y.2.2.2 (C.synX v)) (y.2.2.1, y.1) (a'', b'') * wv C σ v (b'', y.2.1, a'')

lemma ucore_alpha (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) :
    ucore C Γ' (alpha C σ) = fun x => ∑ v, Av C v x.1 * uv C σ Γ' v x.2 := by
  funext x
  obtain ⟨a, b, e, a', r⟩ := x
  rw [alpha_orth]
  simp only [ucore, uv]
  calc ∑ a'', ∑ b'', msqrt (gammaBar C Γ' r (C.synX a)) (a', b) (a'', b'') *
        ∑ v, Av C v a * (cm d m * wv C σ v (b'', e, a''))
      = ∑ a'', ∑ b'', ∑ v, Av C v a * (cm d m *
          (msqrt (gammaBar C Γ' r (C.synX v)) (a', b) (a'', b'') * wv C σ v (b'', e, a''))) := by
        refine Finset.sum_congr rfl (fun a'' _ => Finset.sum_congr rfl (fun b'' _ => ?_))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        by_cases hA : Av C v a = 0
        · rw [hA]; ring
        · rw [Av_ne C hA]; ring
    _ = ∑ a'', ∑ v, ∑ b'', Av C v a * (cm d m *
          (msqrt (gammaBar C Γ' r (C.synX v)) (a', b) (a'', b'') * wv C σ v (b'', e, a''))) := by
        refine Finset.sum_congr rfl (fun a'' _ => ?_)
        exact Finset.sum_comm
    _ = ∑ v, ∑ a'', ∑ b'', Av C v a * (cm d m *
          (msqrt (gammaBar C Γ' r (C.synX v)) (a', b) (a'', b'') * wv C σ v (b'', e, a''))) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        simp only [Finset.mul_sum]

lemma cm_sq : star (cm d m) * cm d m = ((d : ℂ) ^ m)⁻¹ := by
  have h0 : (0:ℝ) ≤ (d:ℝ) ^ m := pow_nonneg (Nat.cast_nonneg d) m
  simp only [cm, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  push_cast; rfl

/-- `⟨γ|U_Γ F_X†ψ′₂⟩ = d^{-m} ∑_v ∑_e ⟨w_{v,e}| √Γ(v_Ā; v_X) |w_{v,e}⟩`. -/
lemma braket_gam (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) :
    braket (gam C σ) (ucore C Γ' (alpha C σ)) = ((d : ℂ) ^ m)⁻¹ * ∑ v, ∑ e,
      star (fun q : (Fin m → ZMod d) × (Fin m → β) => wv C σ v (q.2, e, q.1)) ⬝ᵥ
        (msqrt (gammaBar C Γ' (fun i => v i.1) (C.synX v)) *ᵥ
          (fun q : (Fin m → ZMod d) × (Fin m → β) => wv C σ v (q.2, e, q.1))) := by
  rw [ucore_alpha]
  have h := orth_expand (Av C) (Av_orth C)
    (fun v (y : (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d)) =>
      cm d m * (wv C σ v (y.1, y.2.1, y.2.2.1) * (if y.2.2.2 = (fun i => v i.1) then 1 else 0)))
    (uv C σ Γ')
  unfold gam
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  unfold braket
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  -- collapse the `R̄` sum
  have hr : ∀ b e a', ∑ r : C.BarIdx → ZMod d,
      star (cm d m * (wv C σ v (b, e, a') * (if r = (fun i => v i.1) then 1 else 0))) *
        uv C σ Γ' v (b, e, a', r) =
      star (cm d m * wv C σ v (b, e, a')) * uv C σ Γ' v (b, e, a', fun i => v i.1) := by
    intro b e a'
    rw [Finset.sum_eq_single (fun i => v i.1)]
    · simp
    · intro r _ hr; simp [hr]
    · simp
  simp only [hr]
  simp only [uv, mulVec, dotProduct, Fintype.sum_prod_type, star_mul', Finset.mul_sum]
  -- reorder ∑ b, ∑ e, ∑ a' into ∑ e, ∑ a', ∑ b
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun b _ => ?_))
  refine Finset.sum_congr rfl (fun a'' _ => Finset.sum_congr rfl (fun b'' _ => ?_))
  rw [← cm_sq]
  ring

end Gam

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Gentle2

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

lemma dotF_HT (C : EACSSCode d m) (v a : Fin m → ZMod d) :
    dotF (C.Hᵀ *ᵥ v) a = dotF v (C.H *ᵥ a) := by
  have h1 : dotF (C.Hᵀ *ᵥ v) a = (C.Hᵀ *ᵥ v) ⬝ᵥ a := rfl
  have h2 : dotF v (C.H *ᵥ a) = v ⬝ᵥ (C.H *ᵥ a) := rfl
  rw [h1, h2, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

lemma G_HT (C : EACSSCode d m) (hH : IsUnit C.H.det) (v : Fin m → ZMod d) :
    C.G *ᵥ (C.Hᵀ *ᵥ v) = v := by
  have hT : IsUnit C.Hᵀ.det := by rw [Matrix.det_transpose]; exact hH
  unfold EACSSCode.G
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hT, Matrix.one_mulVec]

/-- `v ↦ Hᵀ v` as an equivalence. -/
noncomputable def htEquiv (C : EACSSCode d m) (hH : IsUnit C.H.det) :
    (Fin m → ZMod d) ≃ (Fin m → ZMod d) where
  toFun v := C.Hᵀ *ᵥ v
  invFun x := C.G *ᵥ x
  left_inv v := G_HT C hH v
  right_inv x := by
    have hT : IsUnit C.Hᵀ.det := by rw [Matrix.det_transpose]; exact hH
    show C.Hᵀ *ᵥ (C.G *ᵥ x) = x
    unfold EACSSCode.G
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, Matrix.one_mulVec]

lemma trace_zconj (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ) (v : Fin m → ZMod d)
    (M : Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) :
    (M * zConjPow (-(C.Hᵀ *ᵥ v)) (sigmaABPow σ)).trace = ∑ e,
      star (fun q : (Fin m → ZMod d) × (Fin m → β) => wv C σ v (q.2, e, q.1)) ⬝ᵥ
        (M *ᵥ (fun q : (Fin m → ZMod d) × (Fin m → β) => wv C σ v (q.2, e, q.1))) := by
  have hdot : ∀ a, dotF (-(C.Hᵀ *ᵥ v)) a = -(dotF v (C.H *ᵥ a)) := by
    intro a
    rw [← dotF_HT]
    unfold dotF
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [neg_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, zConjPow, sigmaABPow, traceOutE,
    hdot, neg_neg, dotProduct, mulVec, Pi.star_apply, wv, star_mul', omegaPow_star]
  simp only [Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun e _ => ?_))
  ring

/-- Coherent gentle measurement for `U_Γ` (Lemma 1 for (19)). -/
lemma gentle2 (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (hΓ : ∀ y, IsPOVM fun x => Γ' x y) :
    succX C σ Γ' ≤ (braket (gam C σ) (ucore C Γ' (alpha C σ))).re := by
  rw [braket_gam]
  unfold succX
  rw [← Equiv.sum_comp (htEquiv C hH)]
  have hdm : ((d : ℂ) ^ m)⁻¹ = (((1 / (d : ℝ) ^ m) : ℝ) : ℂ) := by push_cast; ring
  rw [hdm, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun v _ => ?_)
  have hx : (htEquiv C hH) v = C.Hᵀ *ᵥ v := rfl
  rw [hx, trace_zconj, Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun e _ => ?_)
  have hdpos : (0 : ℝ) ≤ 1 / (d : ℝ) ^ m := by positivity
  apply mul_le_mul_of_nonneg_left _ hdpos
  set W : (Fin m → ZMod d) × (Fin m → β) → ℂ := fun q => wv C σ v (q.2, e, q.1) with hW
  have hGX : C.GX (C.Hᵀ *ᵥ v) = C.synX v := by
    funext i; simp only [EACSSCode.GX, G_HT C hH, EACSSCode.synX]
  have hfb : C.fbar (C.Hᵀ *ᵥ v) = (fun i => v i.1) := by
    funext i; simp only [EACSSCode.fbar, G_HT C hH]
  rw [hGX]
  set Gb := gammaBar C Γ' (fun i : C.BarIdx => v i.1) (C.synX v) with hGb
  -- `Γ′(x; y) ≤ Γ̄(f(x); y)`
  have hle1 : (star W ⬝ᵥ (Γ' (C.Hᵀ *ᵥ v) (C.synX v) *ᵥ W)).re ≤ (star W ⬝ᵥ (Gb *ᵥ W)).re := by
    have hmem : C.Hᵀ *ᵥ v ∈ Finset.univ.filter (fun x => C.fbar x = fun i : C.BarIdx => v i.1) := by
      simp [hfb]
    have hsplit : Gb = Γ' (C.Hᵀ *ᵥ v) (C.synX v) +
        ∑ x ∈ (Finset.univ.filter (fun x => C.fbar x = fun i : C.BarIdx => v i.1)).erase
          (C.Hᵀ *ᵥ v), Γ' x (C.synX v) := by
      rw [hGb, gammaBar, Finset.add_sum_erase _ (fun x => Γ' x (C.synX v)) hmem]
    have hpsd : (∑ x ∈ (Finset.univ.filter (fun x => C.fbar x = fun i : C.BarIdx => v i.1)).erase
          (C.Hᵀ *ᵥ v), Γ' x (C.synX v)).PosSemidef :=
      Matrix.posSemidef_sum _ (fun x _ => (hΓ (C.synX v)).1 x)
    have h := hpsd.dotProduct_mulVec_nonneg W
    rw [hsplit, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    linarith [(Complex.nonneg_iff.mp h).1]
  have hle2 : (star W ⬝ᵥ (Gb *ᵥ W)).re ≤ (star W ⬝ᵥ (msqrt Gb *ᵥ W)).re := by
    have hP : IsPOVM fun r => gammaBar C Γ' r (C.synX v) :=
      ⟨fun r => gammaBar_psd C Γ' hΓ r _, gammaBar_sum C Γ' hΓ _⟩
    exact re_le_sqrt (gammaBar_psd C Γ' hΓ _ _) (povm_le_one hP _) W
  exact hle1.trans hle2

lemma gam_norm (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ) (hσ : IsUnitVec σ) :
    braket (gam C σ) (gam C σ) = 1 := by
  have h := orth_expand (Av C) (Av_orth C)
    (fun v (y : (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d)) =>
      cm d m * (wv C σ v (y.1, y.2.1, y.2.2.1) * (if y.2.2.2 = (fun i => v i.1) then 1 else 0)))
    (fun v (y : (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d)) =>
      cm d m * (wv C σ v (y.1, y.2.1, y.2.2.1) * (if y.2.2.2 = (fun i => v i.1) then 1 else 0)))
  unfold gam
  rw [h]
  have hv : ∀ v : Fin m → ZMod d, braket
      (fun y : (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) =>
        cm d m * (wv C σ v (y.1, y.2.1, y.2.2.1) * (if y.2.2.2 = (fun i => v i.1) then 1 else 0)))
      (fun y => cm d m * (wv C σ v (y.1, y.2.1, y.2.2.1) *
        (if y.2.2.2 = (fun i => v i.1) then 1 else 0))) = ((d : ℂ) ^ m)⁻¹ := by
    intro v
    have hS := sigmaPow_norm (m := m) σ hσ
    unfold braket at hS ⊢
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type] at hS ⊢
    have hr : ∀ b e a', ∑ r : C.BarIdx → ZMod d,
        star (cm d m * (wv C σ v (b, e, a') * (if r = (fun i => v i.1) then 1 else 0))) *
          (cm d m * (wv C σ v (b, e, a') * (if r = (fun i => v i.1) then 1 else 0))) =
        ((d : ℂ) ^ m)⁻¹ * (star (sigmaPow σ (a', b, e)) * sigmaPow σ (a', b, e)) := by
      intro b e a'
      rw [Finset.sum_eq_single (fun i => v i.1)]
      · simp only [if_true, mul_one, wv, star_mul', omegaPow_star]
        rw [← cm_sq]
        have h1 := omegaPow_neg (d := d) (-(dotF v (C.H *ᵥ a')))
        rw [neg_neg] at h1
        calc star (cm d m) * (omegaPow (-(-dotF v (C.H *ᵥ a'))) * star (sigmaPow σ (a', b, e))) *
              (cm d m * (omegaPow (-dotF v (C.H *ᵥ a')) * sigmaPow σ (a', b, e)))
            = star (cm d m) * cm d m * (omegaPow (-(-dotF v (C.H *ᵥ a'))) *
                omegaPow (-dotF v (C.H *ᵥ a'))) * (star (sigmaPow σ (a', b, e)) *
                  sigmaPow σ (a', b, e)) := by ring
          _ = _ := by rw [neg_neg, mul_comm (omegaPow (dotF v (C.H *ᵥ a'))), omegaPow_neg, mul_one]
      · intro r _ hr; simp [hr]
      · simp
    simp only [hr]
    have hsum : ∑ b : Fin m → β, ∑ e : Fin m → E, ∑ a' : Fin m → ZMod d,
        star (sigmaPow σ (a', b, e)) * sigmaPow σ (a', b, e) = 1 := by
      calc ∑ b : Fin m → β, ∑ e : Fin m → E, ∑ a' : Fin m → ZMod d,
            star (sigmaPow σ (a', b, e)) * sigmaPow σ (a', b, e)
          = ∑ b : Fin m → β, ∑ a' : Fin m → ZMod d, ∑ e : Fin m → E,
            star (sigmaPow σ (a', b, e)) * sigmaPow σ (a', b, e) :=
            Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
        _ = ∑ a' : Fin m → ZMod d, ∑ b : Fin m → β, ∑ e : Fin m → E,
            star (sigmaPow σ (a', b, e)) * sigmaPow σ (a', b, e) := Finset.sum_comm
        _ = 1 := hS
    simp only [← Finset.mul_sum, hsum, mul_one]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.out.ne_zero))

end Gentle2

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Wcomp

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

lemma double_sum' {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (V : κ → ℂ) (x : ι) : ∑ y, A x y * ∑ z, B y z * V z = ∑ z, (A * B) x z * V z := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma FX_Fnx (C : EACSSCode d m) :
    siteOp C.inX (PDPCPolar.fourier d) * siteOp (fun t => ¬ C.inX t) (PDPCPolar.fourier d) =
      piOp (fun _ => PDPCPolar.fourier d) := by
  rw [siteOp_eq_piOp, siteOp_eq_piOp, piOp_mul]
  congr 1; funext t
  by_cases h : C.inX t <;> simp [h]

lemma FbarCt_Fall (C : EACSSCode d m) :
    siteOp C.inBar (PDPCPolar.fourier d)ᴴ * piOp (fun _ => PDPCPolar.fourier d) =
      siteOp (fun t => ¬ C.inBar t) (PDPCPolar.fourier d) := by
  rw [siteOp_eq_piOp, siteOp_eq_piOp, piOp_mul]
  congr 1; funext t
  by_cases h : C.inBar t <;> simp [h, fourier_ct_mul]

/-- The ideal state `|ψ″₃⟩` (31): `F_X` applied to `gam`. -/
noncomputable def psi3i (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) → ℂ :=
  fun x => ∑ a'', siteOp C.inX (PDPCPolar.fourier d) x.1 a'' * gam C σ (a'', x.2)

lemma psi3i_eq (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ) :
    psi3i C σ = fun x => ∑ v, piOp (fun _ => PDPCPolar.fourier d) x.1 v *
      (cm d m * (wv C σ v (x.2.1, x.2.2.1, x.2.2.2.1) *
        (if x.2.2.2.2 = (fun i => v i.1) then 1 else 0))) := by
  funext x
  unfold psi3i gam Av
  dsimp only
  rw [← FX_Fnx]
  exact double_sum' (siteOp C.inX (PDPCPolar.fourier d))
    (siteOp (fun t => ¬ C.inX t) (PDPCPolar.fourier d))
    (fun v => cm d m * (wv C σ v (x.2.1, x.2.2.1, x.2.2.2.1) *
      (if x.2.2.2.2 = (fun i => v i.1) then 1 else 0))) x.1

lemma Wop_psi3i (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (a : Fin m → ZMod d) (b : Fin m → β) (e : Fin m → E) (a' : Fin m → ZMod d)
    (r : C.BarIdx → ZMod d) :
    Wop C (psi3i C σ) (a, b, e, a', r) = omegaPow (∑ i : C.BarIdx, r i * a' i.1) *
      (cm d m * ∑ v, siteOp (fun t => ¬ C.inBar t) (PDPCPolar.fourier d) a v *
        (omegaPow (-(dotF v a')) * (if r = (fun i => v i.1) then 1 else 0))) *
      sigmaPow σ (C.H⁻¹ *ᵥ a', b, e) := by
  unfold Wop
  rw [psi3i_eq]
  simp only
  have e1 : ∀ a'', siteOp C.inBar (PDPCPolar.fourier d)ᴴ a a'' *
      (omegaPow (∑ i : C.BarIdx, r i * a' i.1) * ∑ v, piOp (fun _ => PDPCPolar.fourier d) a'' v *
        (cm d m * (wv C σ v (b, e, C.H⁻¹ *ᵥ a') * (if r = (fun i => v i.1) then 1 else 0)))) =
      omegaPow (∑ i : C.BarIdx, r i * a' i.1) * (siteOp C.inBar (PDPCPolar.fourier d)ᴴ a a'' *
        ∑ v, piOp (fun _ => PDPCPolar.fourier d) a'' v *
          (cm d m * (wv C σ v (b, e, C.H⁻¹ *ᵥ a') * (if r = (fun i => v i.1) then 1 else 0)))) := by
    intro a''; ring
  simp only [e1]
  rw [← Finset.mul_sum, double_sum' (siteOp C.inBar (PDPCPolar.fourier d)ᴴ)
    (piOp fun _ => PDPCPolar.fourier d)
    (fun v => cm d m * (wv C σ v (b, e, C.H⁻¹ *ᵥ a') * (if r = (fun i => v i.1) then 1 else 0))) a,
    FbarCt_Fall]
  simp only [wv, H_Hinv C hH, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  ring

lemma ind_prod (C : EACSSCode d m) (r : C.BarIdx → ZMod d) (v : Fin m → ZMod d) :
    (if r = (fun i => v i.1) then (1 : ℂ) else 0) =
      ∏ t, (if h : C.reg t = Reg.bar then (if r ⟨t, h⟩ = v t then 1 else 0) else 1) := by
  by_cases hr : r = (fun i => v i.1)
  · rw [if_pos hr]
    symm
    refine Finset.prod_eq_one (fun t _ => ?_)
    by_cases h : C.reg t = Reg.bar
    · rw [dif_pos h, if_pos]; rw [hr]
    · rw [dif_neg h]
  · rw [if_neg hr]
    symm
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ v i.1 := by
      by_contra hc; push_neg at hc; exact hr (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ i.1) ?_
    rw [dif_pos i.2, if_neg hi]

lemma prod_ind {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ∏ i, (if p i then (1 : ℂ) else 0) = if ∀ i, p i then 1 else 0 := by
  by_cases h : ∀ i, p i
  · rw [if_pos h]; exact Finset.prod_eq_one (fun i _ => by rw [if_pos (h i)])
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

end Wcomp

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Wcomp2

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

lemma prod_eval (C : EACSSCode d m) (a a' : Fin m → ZMod d) (r : C.BarIdx → ZMod d) :
    omegaPow (∑ i : C.BarIdx, r i * a' i.1) *
      (cm d m * ∑ v, siteOp (fun t => ¬ C.inBar t) (PDPCPolar.fourier d) a v *
        (omegaPow (-(dotF v a')) * (if r = (fun i => v i.1) then 1 else 0))) =
    ∏ t, (if h : C.reg t = Reg.bar then ((Real.sqrt d)⁻¹ : ℂ) * (if r ⟨t, h⟩ = a t then 1 else 0)
      else (if a t = a' t then 1 else 0)) := by
  set f : Fin m → ZMod d → ℂ := fun t y =>
    (if ¬ C.inBar t then PDPCPolar.fourier d (a t) y else if a t = y then 1 else 0) *
      (omegaPow (-(y * a' t)) *
        (if h : C.reg t = Reg.bar then (if r ⟨t, h⟩ = y then 1 else 0) else 1)) with hf
  have hterm : ∀ v : Fin m → ZMod d, siteOp (fun t => ¬ C.inBar t) (PDPCPolar.fourier d) a v *
      (omegaPow (-(dotF v a')) * (if r = (fun i => v i.1) then 1 else 0)) = ∏ t, f t (v t) := by
    intro v
    rw [ind_prod, omegaPow_neg_dot, siteOp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [hterm]
  rw [← Fintype.prod_sum f]
  have hph : omegaPow (∑ i : C.BarIdx, r i * a' i.1) =
      ∏ t, (if h : C.reg t = Reg.bar then omegaPow (r ⟨t, h⟩ * a' t) else 1) := by
    rw [omegaPow_sum, Fintype.prod_dite]
    simp
  rw [hph, cm, cm_eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  by_cases h : C.reg t = Reg.bar
  · have hb : C.inBar t := h
    rw [dif_pos h, dif_pos h]
    have hs : ∑ y, f t y = omegaPow (-(a t * a' t)) * (if r ⟨t, h⟩ = a t then 1 else 0) := by
      rw [Finset.sum_eq_single (a t)]
      · simp only [hf, hb, not_true_eq_false, if_false, if_true, one_mul, dif_pos h]
      · intro y _ hy
        simp only [hf, hb, not_true_eq_false, if_false]
        rw [if_neg (Ne.symm hy), zero_mul]
      · simp
    rw [hs]
    by_cases hra : r ⟨t, h⟩ = a t
    · rw [if_pos hra, hra]
      have := omegaPow_neg (d := d) (a t * a' t)
      calc omegaPow (a t * a' t) * (((Real.sqrt d)⁻¹ : ℂ) * (omegaPow (-(a t * a' t)) * 1))
          = ((Real.sqrt d)⁻¹ : ℂ) * (omegaPow (-(a t * a' t)) * omegaPow (a t * a' t)) := by ring
        _ = ((Real.sqrt d)⁻¹ : ℂ) * 1 := by rw [this]
    · rw [if_neg hra]; ring
  · have hb : ¬ C.inBar t := h
    rw [dif_neg h, dif_neg h]
    have hs : ∑ y, f t y = (Real.sqrt d : ℂ) * (if a t = a' t then 1 else 0) := by
      rw [← site_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [hf, hb, not_false_eq_true, if_true, dif_neg h, mul_one]
    rw [hs, one_mul, ← mul_assoc, sqrtd_mul, one_mul]

lemma prod_merge (C : EACSSCode d m) (u : C.BarIdx → ZMod d) (w : C.RestIdx → ZMod d)
    (a' : Fin m → ZMod d) (r : C.BarIdx → ZMod d) :
    ∏ t, (if h : C.reg t = Reg.bar then ((Real.sqrt d)⁻¹ : ℂ) *
      (if r ⟨t, h⟩ = C.merge u w t then 1 else 0)
      else (if C.merge u w t = a' t then 1 else 0)) =
    maxEnt d C.BarIdx (u, r) * (if ∀ i : C.RestIdx, w i = a' i.1 then 1 else 0) := by
  rw [Fintype.prod_dite]
  have h1 : ∀ i : {t // C.reg t = Reg.bar}, C.merge u w i.1 = u i := by
    intro i; simp [EACSSCode.merge, i.2]
  have h2 : ∀ i : {t // ¬ C.reg t = Reg.bar}, C.merge u w i.1 = w i := by
    intro i; simp [EACSSCode.merge, i.2]
  simp only [h1, h2]
  rw [Finset.prod_mul_distrib, prod_ind, prod_ind, Finset.prod_const, Finset.card_univ]
  unfold maxEnt
  dsimp only
  rw [cm_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hur : u = r
  · subst hur
    rw [if_pos (fun i => rfl), if_pos rfl]
    ring
  · have : ¬ ∀ i, r i = u i := fun hc => hur (funext fun i => (hc i).symm)
    rw [if_neg this, if_neg hur]
    ring

/-- The `Ā`-remainder state `ξ` of the ideal output: `|ξ⟩ = ∑ |a′_rest⟩ ⊗ |σ⟩^{⊗m}(H⁻¹a′, ·, ·)`. -/
noncomputable def xi (C : EACSSCode d m) (σ : ZMod d × β × E → ℂ)
    (ω : (C.RestIdx → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d)) : ℂ :=
  if ∀ i : C.RestIdx, ω.1 i = ω.2.2.2 i.1 then sigmaPow σ (C.H⁻¹ *ᵥ ω.2.2.2, ω.2.1, ω.2.2.1) else 0

lemma Wpsi3i_merge (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (u : C.BarIdx → ZMod d) (w : C.RestIdx → ZMod d) (b : Fin m → β) (e : Fin m → E)
    (a' : Fin m → ZMod d) (r : C.BarIdx → ZMod d) :
    Wop C (psi3i C σ) (C.merge u w, b, e, a', r) = maxEnt d C.BarIdx (u, r) * xi C σ (w, b, e, a') := by
  rw [Wop_psi3i C hH, prod_eval, prod_merge]
  unfold xi
  dsimp only
  split_ifs <;> ring

end Wcomp2

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Final

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

lemma maxEnt_unit (κ : Type) [Fintype κ] [DecidableEq κ] : IsUnitVec (maxEnt d κ) := by
  unfold IsUnitVec maxEnt
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  have h0 : (0:ℝ) ≤ (d:ℝ) ^ Fintype.card κ := pow_nonneg (Nat.cast_nonneg d) _
  have hc : star ((Real.sqrt ((d : ℝ) ^ Fintype.card κ))⁻¹ : ℂ) *
      ((Real.sqrt ((d : ℝ) ^ Fintype.card κ))⁻¹ : ℂ) = ((d : ℂ) ^ Fintype.card κ)⁻¹ := by
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
    push_cast; rfl
  have hrow : ∀ u : κ → ZMod d, ∑ v : κ → ZMod d,
      star (if u = v then ((Real.sqrt ((d : ℝ) ^ Fintype.card κ))⁻¹ : ℂ) else 0) *
        (if u = v then ((Real.sqrt ((d : ℝ) ^ Fintype.card κ))⁻¹ : ℂ) else 0) =
      ((d : ℂ) ^ Fintype.card κ)⁻¹ := by
    intro u
    rw [Finset.sum_eq_single u]
    · simp only [if_true]; exact hc
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.out.ne_zero))

lemma xi_norm (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (hσ : IsUnitVec σ) : (braket (xi C σ) (xi C σ)).re ≤ 1 := by
  have hp := psi1_norm C hH σ hσ
  have e : braket (xi C σ) (xi C σ) = braket (psi1 C σ) (psi1 C σ) := by
    unfold braket
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, xi]
    rw [Finset.sum_comm]
    -- ∑ b, ∑ w, ∑ e, ∑ a'
    calc ∑ b : Fin m → β, ∑ w : C.RestIdx → ZMod d, ∑ e : Fin m → E, ∑ a' : Fin m → ZMod d,
          star (if ∀ i : C.RestIdx, w i = a' i.1 then sigmaPow σ (C.H⁻¹ *ᵥ a', b, e) else 0) *
            (if ∀ i : C.RestIdx, w i = a' i.1 then sigmaPow σ (C.H⁻¹ *ᵥ a', b, e) else 0)
        = ∑ b : Fin m → β, ∑ e : Fin m → E, ∑ a' : Fin m → ZMod d, ∑ w : C.RestIdx → ZMod d,
          star (if ∀ i : C.RestIdx, w i = a' i.1 then sigmaPow σ (C.H⁻¹ *ᵥ a', b, e) else 0) *
            (if ∀ i : C.RestIdx, w i = a' i.1 then sigmaPow σ (C.H⁻¹ *ᵥ a', b, e) else 0) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ b : Fin m → β, ∑ e : Fin m → E, ∑ a' : Fin m → ZMod d,
          star (sigmaPow σ (C.H⁻¹ *ᵥ a', b, e)) * sigmaPow σ (C.H⁻¹ *ᵥ a', b, e) := by
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun e _ =>
            Finset.sum_congr rfl (fun a' _ => ?_)))
          rw [Finset.sum_eq_single (fun i : C.RestIdx => a' i.1)]
          · rw [if_pos (fun i => rfl)]
          · intro w _ hw
            have : ¬ ∀ i : C.RestIdx, w i = a' i.1 := fun hc => hw (funext hc)
            rw [if_neg this, star_zero, zero_mul]
          · simp
      _ = ∑ a' : Fin m → ZMod d, ∑ b : Fin m → β, ∑ e : Fin m → E,
          star (sigmaPow σ (C.H⁻¹ *ᵥ a', b, e)) * sigmaPow σ (C.H⁻¹ *ᵥ a', b, e) := by
          calc _ = ∑ b : Fin m → β, ∑ a' : Fin m → ZMod d, ∑ e : Fin m → E,
                star (sigmaPow σ (C.H⁻¹ *ᵥ a', b, e)) * sigmaPow σ (C.H⁻¹ *ᵥ a', b, e) :=
                Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
            _ = _ := Finset.sum_comm
      _ = _ := by simp only [psi1]
  rw [e, hp, Complex.one_re]

end Final

end T1

namespace T1

open E38Aux L4
open scoped Kronecker

section Final2

variable {d : ℕ} [hd : Fact d.Prime] {m : ℕ} {β E : Type} [Fintype β] [DecidableEq β]
  [Fintype E] [DecidableEq E]

/-- The register split `Aᵐ ≅ Ā × (rest)`, together with the other registers. -/
def eS (C : EACSSCode d m) :
    ((C.BarIdx → ZMod d) × (C.BarIdx → ZMod d)) ×
      ((C.RestIdx → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d)) ≃
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) where
  toFun p := (C.merge p.1.1 p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1.2)
  invFun x := (((fun i => x.1 i.1), x.2.2.2.2), ((fun i => x.1 i.1), x.2.1, x.2.2.1, x.2.2.2.1))
  left_inv p := by
    obtain ⟨⟨u, r⟩, w, b, e, a'⟩ := p
    have h1 : (fun i : C.BarIdx => C.merge u w i.1) = u := by
      funext i; simp [EACSSCode.merge, i.2]
    have h2 : (fun i : C.RestIdx => C.merge u w i.1) = w := by
      funext i; simp [EACSSCode.merge, i.2]
    simp only [h1, h2]
  right_inv x := by
    obtain ⟨a, b, e, a', r⟩ := x
    have : C.merge (fun i : C.BarIdx => a i.1) (fun i : C.RestIdx => a i.1) = a := by
      funext t; unfold EACSSCode.merge; split_ifs <;> rfl
    simp only [this]

lemma overlap (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (Ψ : (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) →
      ℂ) :
    braket (Wop C (psi3i C σ)) Ψ = ∑ ur, ∑ ω, star (maxEnt d C.BarIdx ur) * star (xi C σ ω) *
      Ψ (C.merge ur.1 ω.1, ω.2.1, ω.2.2.1, ω.2.2.2, ur.2) := by
  unfold braket
  simp only [dotProduct, Pi.star_apply]
  rw [← Equiv.sum_comp (eS C), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun ur _ => Finset.sum_congr rfl (fun ω _ => ?_))
  obtain ⟨u, r⟩ := ur
  obtain ⟨w, b, e, a'⟩ := ω
  show star (Wop C (psi3i C σ) (C.merge u w, b, e, a', r)) * Ψ (C.merge u w, b, e, a', r) = _
  rw [Wpsi3i_merge C hH, star_mul']

lemma margBarR_eq (C : EACSSCode d m)
    (Ψ : (Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) →
      ℂ) :
    margBarR C Ψ = fun u u' => ∑ ω : (C.RestIdx → ZMod d) × (Fin m → β) × (Fin m → E) ×
      (Fin m → ZMod d), Ψ (C.merge u.1 ω.1, ω.2.1, ω.2.2.1, ω.2.2.2, u.2) *
        star (Ψ (C.merge u'.1 ω.1, ω.2.1, ω.2.2.1, ω.2.2.2, u'.2)) := by
  ext u u'
  simp only [margBarR, Fintype.sum_prod_type]

end Final2

end T1

open T1 in
/-- arXiv:2610.03674v1, Theorem 1. -/
theorem solution (d m : ℕ) [Fact d.Prime] {β E : Type} [Fintype β] [DecidableEq β] [Fintype E]
    [DecidableEq E] (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (hσ : IsUnitVec σ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (hΛ : ∀ y, IsPOVM fun z => Λ z y)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (hΓ : ∀ y, IsPOVM fun x => Γ' x y) (εZ εX : ℝ) (h18 : 1 - εZ ≤ succZ C σ Λ)
    (h19 : 1 - εX ≤ succX C σ Γ') :
    1 - (Real.sqrt εX + Real.sqrt εZ) ^ 2 ≤ outFid C σ Λ Γ' := by
  classical
  -- the coherent decoder `F_X U_Γ F_X†`
  set UG : ((Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) → ℂ) →
      ((Fin m → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) → ℂ) :=
    fun ψ x => ∑ a'', siteOp C.inX (PDPCPolar.fourier d) x.1 a'' *
      ucore C Γ' (fun y => ∑ a''', siteOp C.inX (PDPCPolar.fourier d)ᴴ y.1 a''' * ψ (a''', y.2))
        (a'', x.2) with hUG
  have hPsi : Psi C σ Λ Γ' = Wop C (UG (psi2 C σ Λ)) := rfl
  have UG_isom : ∀ ψ φ, braket (UG ψ) (UG φ) = braket ψ φ := by
    intro ψ φ
    have h1 := aOp_isom (α := Fin m → ZMod d)
      (R := (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d))
      (siteOp C.inX (PDPCPolar.fourier d)) (siteOp_F_unitary _)
      (ucore C Γ' (fun y => ∑ a''', siteOp C.inX (PDPCPolar.fourier d)ᴴ y.1 a''' * ψ (a''', y.2)))
      (ucore C Γ' (fun y => ∑ a''', siteOp C.inX (PDPCPolar.fourier d)ᴴ y.1 a''' * φ (a''', y.2)))
    have h2 := ucore_isom C Γ' hΓ
      (fun y => ∑ a''', siteOp C.inX (PDPCPolar.fourier d)ᴴ y.1 a''' * ψ (a''', y.2))
      (fun y => ∑ a''', siteOp C.inX (PDPCPolar.fourier d)ᴴ y.1 a''' * φ (a''', y.2))
    have h3 := aOp_isom (α := Fin m → ZMod d)
      (R := (Fin m → β) × (Fin m → E) × (Fin m → ZMod d))
      (siteOp C.inX (PDPCPolar.fourier d)ᴴ) (siteOp_Fct_unitary _) ψ φ
    exact h1.trans (h2.trans h3)
  have hUGi : UG (psi2i C σ) = fun x => ∑ a'', siteOp C.inX (PDPCPolar.fourier d) x.1 a'' *
      ucore C Γ' (alpha C σ) (a'', x.2) := by
    rw [hUG]
    dsimp only
    rw [aOp_psi2i C hH σ]
  have hgam := aOp_isom (α := Fin m → ZMod d)
      (R := (Fin m → β) × (Fin m → E) × (Fin m → ZMod d) × (C.BarIdx → ZMod d))
      (siteOp C.inX (PDPCPolar.fourier d)) (siteOp_F_unitary _)
  have hab : braket (psi3i C σ) (UG (psi2i C σ)) = braket (gam C σ) (ucore C Γ' (alpha C σ)) := by
    rw [hUGi]
    exact hgam (gam C σ) (ucore C Γ' (alpha C σ))
  have haa : braket (psi3i C σ) (psi3i C σ) = 1 :=
    (hgam (gam C σ) (gam C σ)).trans (gam_norm C σ hσ)
  have hbb : braket (UG (psi2i C σ)) (UG (psi2i C σ)) = 1 :=
    (UG_isom _ _).trans (psi2i_norm C hH σ hσ)
  have hcc : braket (UG (psi2 C σ Λ)) (UG (psi2 C σ Λ)) = 1 :=
    (UG_isom _ _).trans (psi2_norm C hH σ hσ Λ hΛ)
  have h1 : 1 - εX ≤ (braket (psi3i C σ) (UG (psi2i C σ))).re := by
    rw [hab]; exact h19.trans (gentle2 C hH σ Γ' hΓ)
  have h2 : 1 - εZ ≤ (braket (UG (psi2i C σ)) (UG (psi2 C σ Λ))).re := by
    rw [UG_isom]; exact h18.trans (gentle1 C hH σ Λ hΛ)
  have htri := tri (psi3i C σ) (UG (psi2i C σ)) (UG (psi2 C σ Λ)) haa hbb hcc εX εZ h1 h2
  have hW : braket (psi3i C σ) (UG (psi2 C σ Λ)) = braket (Wop C (psi3i C σ)) (Psi C σ Λ Γ') := by
    rw [hPsi, Wop_isom C hH]
  have hfid := rootFid_ge (maxEnt d C.BarIdx) (maxEnt_unit C.BarIdx)
    (fun ur (ω : (C.RestIdx → ZMod d) × (Fin m → β) × (Fin m → E) × (Fin m → ZMod d)) =>
      Psi C σ Λ Γ' (C.merge ur.1 ω.1, ω.2.1, ω.2.2.1, ω.2.2.2, ur.2)) (xi C σ) (xi_norm C hH σ hσ)
  unfold outFid
  rw [margBarR_eq]
  calc 1 - (Real.sqrt εX + Real.sqrt εZ) ^ 2 ≤ (braket (psi3i C σ) (UG (psi2 C σ Λ))).re := htri
    _ = _ := by rw [hW, overlap C hH σ]
    _ ≤ _ := hfid

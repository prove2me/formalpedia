-- Prove2me | solution 1 for QSPHamSim.Main.achievable_AC
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T05:57:56.313062+00:00
-- url     : https://prove2.me/submissions/e99ddf87-15ee-42e8-aa24-8c5a846fbcc9

import Mathlib
import Definitions.hex_b0.hex_5f.Def_QSPHamSim_Main_Setting
import Theorems.hex_06.hex_d8.Thm_QSPHamSim_Main_sos_completion

set_option autoImplicit false

open QSPHamSim.Main Matrix Complex Finset Polynomial
open scoped Kronecker ComplexConjugate

noncomputable section

/-! ### Part 1: Single-qubit rotation decomposition and projector algebra -/

private def qsp_E (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) / 2 * I)

private def qsp_Pi (φ : ℝ) : QubitMatrix :=
  !![(1 : ℂ) / 2, Complex.exp (-(φ : ℂ) * I) / 2; Complex.exp ((φ : ℂ) * I) / 2, 1 / 2]

private theorem qsp_diag2 (a b : ℂ) : Matrix.diagonal ![a, b] = !![a, 0; 0, b] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem qsp_R_eq (φ θ : ℝ) :
    R φ θ = qsp_E (-1) θ • qsp_Pi φ + qsp_E 1 θ • (1 - qsp_Pi φ) := by
  set u : ℂ := Complex.exp ((φ : ℂ) * I) with hu
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hub : Complex.exp (-(φ : ℂ) * I) = u⁻¹ := by
    rw [hu, ← Complex.exp_neg]; ring_nf
  have hub2 : Complex.exp (-((φ : ℂ) * I)) = u⁻¹ := by rw [← hub]; ring_nf
  set s : ℂ := -(Complex.I * ((θ / 2 : ℝ) : ℂ)) with hs
  let V : QubitMatrix := !![1, 1; u, -u]
  let W : QubitMatrix := !![1 / 2, u⁻¹ / 2; 1 / 2, -u⁻¹ / 2]
  have hWV : W * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, V, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hVinv : V⁻¹ = W := Matrix.inv_eq_left_inv hWV
  have hVunit : IsUnit V := by
    have : IsUnit (W * V) := by rw [hWV]; exact isUnit_one
    exact isUnit_of_mul_isUnit_right this
  have hcos : ((Real.cos φ : ℝ) : ℂ) = (u + u⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, hu, ← Complex.exp_neg]; ring_nf
  have hsin : ((Real.sin φ : ℝ) : ℂ) = (u - u⁻¹) / (2 * I) := by
    have h2 : (2 * I) ≠ 0 := by simp
    rw [eq_div_iff h2, Complex.ofReal_sin, Complex.sin, ← hu, hub]
    linear_combination (u⁻¹ - u) * Complex.I_sq
  have hXY : (Real.cos φ • sigmaX + Real.sin φ • sigmaY : QubitMatrix) = !![0, u⁻¹; u, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaX, sigmaY, Complex.real_smul, hcos, hsin, -Complex.ofReal_cos,
        -Complex.ofReal_sin]
    · field_simp; ring
    · field_simp; ring
  have harg : (s • (Real.cos φ • sigmaX + Real.sin φ • sigmaY) : QubitMatrix) =
      V * Matrix.diagonal ![s, -s] * V⁻¹ := by
    rw [hVinv, hXY, qsp_diag2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, W, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  unfold R
  rw [← hs, harg, Matrix.exp_conj _ _ hVunit, Matrix.exp_diagonal, hVinv]
  have he1 : NormedSpace.exp ![s, -s] = ![qsp_E (-1) θ, qsp_E 1 θ] := by
    rw [Pi.exp_def]
    ext i
    fin_cases i <;>
    · simp [← Complex.exp_eq_exp_ℂ, qsp_E, hs]
      ring_nf
  rw [he1, qsp_diag2]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [V, W, qsp_Pi, hub2, Matrix.mul_apply, Fin.sum_univ_two]; left; norm_num
  · simp [V, W, qsp_Pi, hub2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [V, W, qsp_Pi, hub2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [V, W, qsp_Pi, hub2, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hu0]; ring

private theorem qsp_E_add (a b : ℤ) (θ : ℝ) : qsp_E a θ * qsp_E b θ = qsp_E (a + b) θ := by
  unfold qsp_E; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem qsp_E_zero_left (θ : ℝ) : qsp_E 0 θ = 1 := by simp [qsp_E]

private theorem qsp_E_at_zero (k : ℤ) : qsp_E k 0 = 1 := by simp [qsp_E]

private theorem qsp_E_conj (k : ℤ) (θ : ℝ) : conj (qsp_E k θ) = qsp_E (-k) θ := by
  unfold qsp_E; rw [← Complex.exp_conj]; congr 1
  simp [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]; ring

private theorem qsp_E_star (k : ℤ) (θ : ℝ) : star (qsp_E k θ) = qsp_E (-k) θ :=
  qsp_E_conj k θ

private theorem qsp_expPhi_neg (φ : ℝ) :
    Complex.exp (-((φ : ℂ) * I)) = (Complex.exp ((φ : ℂ) * I))⁻¹ :=
  Complex.exp_neg _

private theorem qsp_expPhi (φ : ℝ) :
    Complex.exp (-(φ : ℂ) * I) = (Complex.exp ((φ : ℂ) * I))⁻¹ := by
  rw [neg_mul, Complex.exp_neg]

private theorem qsp_conj_expPhi (φ : ℝ) :
    conj (Complex.exp ((φ : ℂ) * I)) = (Complex.exp ((φ : ℂ) * I))⁻¹ := by
  rw [← Complex.exp_conj, ← qsp_expPhi]; congr 1; simp

private theorem qsp_Pi_idem (φ : ℝ) : qsp_Pi φ * qsp_Pi φ = qsp_Pi φ := by
  have hu := Complex.exp_ne_zero ((φ : ℂ) * I)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qsp_Pi, qsp_expPhi_neg, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

private theorem qsp_Pi_star (φ : ℝ) : star (qsp_Pi φ) = qsp_Pi φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qsp_Pi, qsp_expPhi_neg, Matrix.star_apply, qsp_conj_expPhi]

private theorem qsp_ZZ : sigmaZ * sigmaZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem qsp_ZPi (φ : ℝ) : (1 - qsp_Pi φ) * sigmaZ = sigmaZ * qsp_Pi φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qsp_Pi, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem qsp_PiZ (φ : ℝ) : qsp_Pi φ * sigmaZ = sigmaZ * (1 - qsp_Pi φ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qsp_Pi, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem qsp_R_zero (φ : ℝ) : R φ 0 = 1 := by
  rw [qsp_R_eq, qsp_E_at_zero, qsp_E_at_zero, one_smul, one_smul, add_sub_cancel]

private theorem qsp_R_unitary (φ θ : ℝ) : star (R φ θ) * R φ θ = 1 := by
  rw [qsp_R_eq]
  set P := qsp_Pi φ
  have hPP : P * P = P := qsp_Pi_idem φ
  have hPs : star P = P := qsp_Pi_star φ
  have hw : qsp_E 1 θ * qsp_E (-1) θ = 1 := by rw [qsp_E_add]; simp [qsp_E_zero_left]
  rw [star_add, star_smul, star_smul, star_sub, star_one, hPs, qsp_E_star, qsp_E_star]
  simp only [neg_neg, add_mul, mul_add, smul_mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul,
    hPP, sub_self, smul_zero, zero_add, add_zero]
  rw [hw, mul_comm (qsp_E (-1) θ), hw, one_smul, one_smul]
  abel

private theorem qsp_list_prod_unitary :
    ∀ L : List QubitMatrix, (∀ M ∈ L, star M * M = 1) → star L.prod * L.prod = 1 := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons M Ms ih =>
    intro hM
    have h1 : star M * M = 1 := hM M (List.mem_cons_self ..)
    have h2 : star Ms.prod * Ms.prod = 1 := ih (fun X hX => hM X (List.mem_cons_of_mem M hX))
    rw [List.prod_cons, star_mul]
    calc star Ms.prod * star M * (M * Ms.prod)
        = star Ms.prod * (star M * M) * Ms.prod := by simp only [mul_assoc]
      _ = star Ms.prod * Ms.prod := by rw [h1, mul_one]
      _ = 1 := h2

private theorem qsp_seq_unitary (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    star (qspSeq N φ θ) * qspSeq N φ θ = 1 := by
  unfold qspSeq
  apply qsp_list_prod_unitary
  intro M hM
  rw [List.mem_reverse, List.mem_ofFn] at hM
  obtain ⟨k, rfl⟩ := hM
  exact qsp_R_unitary (φ k) θ

/-! ### Part 2: Laurent peeling, coefficient extraction, and QSP phase synthesis -/

private def qsp_ev (n : ℕ) (c : ℕ → QubitMatrix) (θ : ℝ) : QubitMatrix :=
  ∑ j ∈ range (n + 1), qsp_E (2 * (j : ℤ) - n) θ • c j

private theorem qsp_peel (m : ℕ) (c : ℕ → QubitMatrix) (φ : ℝ)
    (hsym : ∀ j ≤ m + 1, c (m + 1 - j) = sigmaZ * c j * sigmaZ)
    (hP : qsp_Pi φ * c (m + 1) = 0) (θ : ℝ) :
    qsp_ev (m + 1) c θ =
      R φ θ * qsp_ev m (fun j => (1 - qsp_Pi φ) * c (j + 1) + qsp_Pi φ * c j) θ := by
  set P := qsp_Pi φ with hPdef
  have hPP : P * P = P := qsp_Pi_idem φ
  have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have h1P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have h11 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, hP1, sub_zero]
  have h0 : (1 - P) * c 0 = 0 := by
    have hc0 : c 0 = sigmaZ * c (m + 1) * sigmaZ := by simpa using hsym (m + 1) le_rfl
    rw [hc0, ← mul_assoc, ← mul_assoc, hPdef, qsp_ZPi, mul_assoc sigmaZ, ← hPdef, hP,
      mul_zero, zero_mul]
  have key : ∀ j : ℕ, (qsp_E (-1) θ • P + qsp_E 1 θ • (1 - P)) *
      (qsp_E (2 * (j : ℤ) - (m : ℕ)) θ • ((1 - P) * c (j + 1) + P * c j)) =
      qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • (P * c j) +
      qsp_E (2 * ((j + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • ((1 - P) * c (j + 1)) := by
    intro j
    have e1 : qsp_E (-1) θ * qsp_E (2 * (j : ℤ) - (m : ℕ)) θ =
        qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ := by
      rw [qsp_E_add]; congr 1; push_cast; ring
    have e2 : qsp_E 1 θ * qsp_E (2 * (j : ℤ) - (m : ℕ)) θ =
        qsp_E (2 * ((j + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) θ := by
      rw [qsp_E_add]; congr 1; push_cast; ring
    rw [add_mul, smul_mul_smul_comm, smul_mul_smul_comm, e1, e2]
    simp only [mul_add, ← mul_assoc, hPP, hP1, h1P, h11, zero_mul, add_zero, zero_add]
  rw [qsp_R_eq, ← hPdef]
  unfold qsp_ev
  rw [Finset.mul_sum]
  simp_rw [key]
  rw [Finset.sum_add_distrib]
  have hsplit : ∀ j : ℕ, qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • c j =
      qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • (P * c j) +
      qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • ((1 - P) * c j) := by
    intro j; rw [← smul_add, ← add_mul, add_sub_cancel, one_mul]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun j => qsp_E _ θ • (P * c j)),
    Finset.sum_range_succ' (fun j => qsp_E (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) θ • ((1 - P) * c j)),
    hP, h0, smul_zero, smul_zero, add_zero, add_zero]

private theorem qsp_circle_E (z : ℂ) (hz : ‖z‖ = 1) : ∃ θ : ℝ, qsp_E 1 θ = z := by
  refine ⟨2 * Complex.arg z, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simp only [Complex.ofReal_one, one_mul] at h
  calc qsp_E 1 (2 * Complex.arg z)
      = Complex.exp ((Complex.arg z : ℂ) * I) := by unfold qsp_E; congr 1; push_cast; ring
    _ = z := h

private theorem qsp_circle_infinite : {z : ℂ | ‖z‖ = 1}.Infinite := by
  have hinj : Set.InjOn (fun t : ℝ => Complex.exp (t * I)) (Set.Ioo 0 1) := by
    intro x hx y hy hxy
    have h1 := Complex.arg_cos_add_sin_mul_I (θ := x)
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_gt_three]⟩
    have h2 := Complex.arg_cos_add_sin_mul_I (θ := y)
      ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_gt_three]⟩
    rw [← Complex.exp_mul_I] at h1 h2
    rw [← h1, ← h2]
    exact congrArg Complex.arg hxy
  have himg := (Set.infinite_image_iff hinj).2 (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1))
  refine himg.mono ?_
  rintro z ⟨t, -, rfl⟩
  simp [Complex.norm_exp_ofReal_mul_I]

private theorem qsp_poly_eq_zero (P : Polynomial ℂ) (h : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = 0) :
    P = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot P (qsp_circle_infinite.mono (fun z hz => h z hz))

private theorem qsp_extract {ι : Type*} (s : Finset ι) (e : ι → ℤ) (a : ι → ℂ) (b : ℂ)
    (e0 : ℤ) (h : ∀ θ : ℝ, ∑ i ∈ s, a i * qsp_E (e i) θ = b * qsp_E e0 θ) (m : ℤ)
    (hm : m ≠ e0) : ∑ i ∈ s.filter (fun i => e i = m), a i = 0 := by
  classical
  set K : ℕ := (∑ i ∈ s, (e i).natAbs) + e0.natAbs with hKdef
  have hK : ∀ i ∈ s, 0 ≤ e i + K := by
    intro i hi
    have : (e i).natAbs ≤ ∑ i ∈ s, (e i).natAbs :=
      Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) hi
    omega
  have hK0 : 0 ≤ e0 + K := by omega
  have hpow : ∀ θ : ℝ, ∀ k : ℤ, 0 ≤ k → qsp_E 1 θ ^ k.toNat = qsp_E k θ := by
    intro θ k hk
    unfold qsp_E
    rw [← Complex.exp_nat_mul]; congr 1
    have : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hk
    rw [this]; push_cast; ring
  have hshift : ∀ θ : ℝ, ∀ k : ℤ, qsp_E (k + K) θ = qsp_E K θ * qsp_E k θ := by
    intro θ k; rw [qsp_E_add]; congr 1; ring
  let P : Polynomial ℂ := (∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ (e i + K).toNat) -
    Polynomial.C b * Polynomial.X ^ (e0 + K).toNat
  have hP : P = 0 := by
    apply qsp_poly_eq_zero
    intro z hz
    obtain ⟨θ, rfl⟩ := qsp_circle_E z hz
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hpow θ _ (hK i hi)]), hpow θ _ hK0]
    calc (∑ i ∈ s, a i * qsp_E (e i + K) θ) - b * qsp_E (e0 + K) θ
        = qsp_E K θ * ((∑ i ∈ s, a i * qsp_E (e i) θ) - b * qsp_E e0 θ) := by
          rw [mul_sub, Finset.mul_sum]
          simp only [hshift]
          congr 1
          · exact Finset.sum_congr rfl (fun i _ => by ring)
          · ring
      _ = 0 := by rw [h θ, sub_self, mul_zero]
  have hc := congrArg (fun P : Polynomial ℂ => P.coeff (m + K).toNat) hP
  simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  by_cases hmK : 0 ≤ m + K
  · have hne0 : (m + K).toNat ≠ (e0 + K).toNat := by
      intro h'
      have h1 := Int.toNat_of_nonneg hmK
      have h2 := Int.toNat_of_nonneg hK0
      apply hm; omega
    rw [if_neg hne0, sub_zero] at hc
    rw [Finset.sum_filter]
    trans (∑ x ∈ s, if (m + ↑K).toNat = (e x + ↑K).toNat then a x else 0)
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have hKi := hK i hi
      have h1 := Int.toNat_of_nonneg hmK
      have h2 := Int.toNat_of_nonneg hKi
      by_cases hi' : e i = m
      · rw [if_pos hi', if_pos (by rw [hi'])]
      · rw [if_neg hi', if_neg (by omega)]
    · exact hc
  · rw [Finset.sum_filter]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have := hK i hi
    rw [if_neg (by omega)]

private theorem qsp_star_ev_mul (n : ℕ) (c : ℕ → QubitMatrix) (θ : ℝ) :
    star (qsp_ev n c θ) * qsp_ev n c θ =
      ∑ p ∈ range (n + 1) ×ˢ range (n + 1),
        qsp_E (2 * (p.2 : ℤ) - 2 * (p.1 : ℤ)) θ • (star (c p.1) * c p.2) := by
  unfold qsp_ev
  rw [star_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [star_smul, smul_mul_smul_comm, qsp_E_star, qsp_E_add]
  congr 2; ring

private theorem qsp_ev_mul_star (n : ℕ) (c : ℕ → QubitMatrix) (θ : ℝ) :
    qsp_ev n c θ * star (qsp_ev n c θ) =
      ∑ p ∈ range (n + 1) ×ˢ range (n + 1),
        qsp_E (2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)) θ • (c p.1 * star (c p.2)) := by
  unfold qsp_ev
  rw [star_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [star_smul, smul_mul_smul_comm, qsp_E_star, qsp_E_add]
  congr 2; ring

private theorem qsp_filter_corner (n : ℕ) (hn : 1 ≤ n) :
    (range (n + 1) ×ˢ range (n + 1)).filter
      (fun p : ℕ × ℕ => 2 * (p.2 : ℤ) - 2 * (p.1 : ℤ) = -2 * (n : ℤ)) = {(n, 0)} := by
  ext ⟨j, k⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
    Prod.mk.injEq]
  omega

private theorem qsp_unit_coeff (n : ℕ) (hn : 1 ≤ n) (c : ℕ → QubitMatrix)
    (hU : ∀ θ, star (qsp_ev n c θ) * qsp_ev n c θ = 1) : star (c n) * c 0 = 0 := by
  ext a b
  have key : ∀ θ : ℝ, ∑ p ∈ range (n + 1) ×ˢ range (n + 1),
      (star (c p.1) * c p.2) a b * qsp_E (2 * (p.2 : ℤ) - 2 * (p.1 : ℤ)) θ =
      (1 : QubitMatrix) a b * qsp_E 0 θ := by
    intro θ
    have := congrArg (fun M : QubitMatrix => M a b) (hU θ)
    simp only [qsp_star_ev_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [qsp_E_zero_left, mul_one, ← this]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  have := qsp_extract _ (fun p : ℕ × ℕ => 2 * (p.2 : ℤ) - 2 * (p.1 : ℤ))
    (fun p => (star (c p.1) * c p.2) a b) _ 0 key (-2 * (n : ℤ)) (by omega)
  rw [qsp_filter_corner n hn, Finset.sum_singleton] at this
  simpa using this

private theorem qsp_unit_coeff' (n : ℕ) (hn : 1 ≤ n) (c : ℕ → QubitMatrix)
    (hU : ∀ θ, qsp_ev n c θ * star (qsp_ev n c θ) = 1) : c 0 * star (c n) = 0 := by
  ext a b
  have key : ∀ θ : ℝ, ∑ p ∈ range (n + 1) ×ˢ range (n + 1),
      (c p.2 * star (c p.1)) a b * qsp_E (2 * (p.2 : ℤ) - 2 * (p.1 : ℤ)) θ =
      (1 : QubitMatrix) a b * qsp_E 0 θ := by
    intro θ
    have := congrArg (fun M : QubitMatrix => M a b) (hU θ)
    simp only [qsp_ev_mul_star, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [qsp_E_zero_left, mul_one, ← this]
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
  have := qsp_extract _ (fun p : ℕ × ℕ => 2 * (p.2 : ℤ) - 2 * (p.1 : ℤ))
    (fun p => (c p.2 * star (c p.1)) a b) _ 0 key (-2 * (n : ℤ)) (by omega)
  rw [qsp_filter_corner n hn, Finset.sum_singleton] at this
  simpa using this

private theorem qsp_exists_phase (M : QubitMatrix)
    (h1 : star M * sigmaZ * M = 0) (h2 : M * sigmaZ * star M = 0) :
    ∃ φ : ℝ, qsp_Pi φ * M = 0 := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have h1_00 : conj a * a = conj c * c := by
    have := congrArg (fun X : QubitMatrix => X 0 0) h1
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, sigmaZ, Fin.sum_univ_two,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    change conj (M 0 0) * M 0 0 = conj (M 1 0) * M 1 0
    linear_combination this
  have h1_01 : conj a * b = conj c * d := by
    have := congrArg (fun X : QubitMatrix => X 0 1) h1
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, sigmaZ, Fin.sum_univ_two,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    change conj (M 0 0) * M 0 1 = conj (M 1 0) * M 1 1
    linear_combination this
  have h2_00 : a * conj a = b * conj b := by
    have := congrArg (fun X : QubitMatrix => X 0 0) h2
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, sigmaZ, Fin.sum_univ_two,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    change M 0 0 * conj (M 0 0) = M 0 1 * conj (M 0 1)
    linear_combination this
  have h2_11 : c * conj c = d * conj d := by
    have := congrArg (fun X : QubitMatrix => X 1 1) h2
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, sigmaZ, Fin.sum_univ_two,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    change M 1 0 * conj (M 1 0) = M 1 1 * conj (M 1 1)
    linear_combination this
  by_cases ha : a = 0
  · have hb : b = 0 := by
      have : b * conj b = 0 := by rw [← h2_00, ha, zero_mul]
      simpa using this
    have hc : c = 0 := by
      have : conj c * c = 0 := by rw [← h1_00, ha, mul_zero]
      simpa using this
    have hd : d = 0 := by
      have : d * conj d = 0 := by rw [← h2_11, hc, zero_mul]
      simpa using this
    refine ⟨0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qsp_Pi, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, ha, hb, hc, hd]
  · have hca : conj a ≠ 0 := by simpa using ha
    have hc : c ≠ 0 := by
      intro hc0
      have : conj a * a = 0 := by rw [h1_00, hc0, mul_zero]
      exact mul_ne_zero hca ha this
    have hns : Complex.normSq c = Complex.normSq a := by
      have h1' : ((Complex.normSq a : ℝ) : ℂ) = ((Complex.normSq c : ℝ) : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, h1_00]
      exact_mod_cast h1'.symm
    have hnorm : ‖-c / a‖ = 1 := by
      rw [norm_div, norm_neg]
      have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      have hnc : ‖c‖ = ‖a‖ := by
        have hsq : ‖c‖ ^ 2 = ‖a‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, hns]
        nlinarith [norm_nonneg c, norm_nonneg a]
      rw [hnc, div_self hna]
    set φ : ℝ := Complex.arg (-c / a)
    have hexp : Complex.exp ((φ : ℂ) * I) = -c / a := by
      have h := Complex.norm_mul_exp_arg_mul_I (-c / a)
      rw [hnorm] at h
      simpa [φ] using h
    have hexp_neg : Complex.exp (-((φ : ℂ) * I)) = -a / c := by
      rw [Complex.exp_neg, hexp]
      field_simp
    have hcb : c * b = a * d := by
      have h0 : conj a * (c * b - a * d) = 0 := by
        calc conj a * (c * b - a * d)
            = c * (conj a * b) - (conj a * a) * d := by ring
          _ = c * (conj c * d) - (conj c * c) * d := by rw [h1_01, h1_00]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hca)
    refine ⟨φ, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qsp_Pi, Matrix.mul_apply, Fin.sum_univ_two, neg_mul, hexp, hexp_neg] <;>
      simp only [show M 0 0 = a from rfl, show M 0 1 = b from rfl,
        show M 1 0 = c from rfl, show M 1 1 = d from rfl] <;>
      field_simp [ha, hc]
    · ring
    · linear_combination hcb
    · ring
    · linear_combination -hcb

private theorem qsp_mul_star_eq_one {M : QubitMatrix} (h : star M * M = 1) : M * star M = 1 := by
  have hinv : M⁻¹ = star M := Matrix.inv_eq_left_inv h
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr fun hd => by
    have h1 : (star M).det * M.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
    rw [hd, mul_zero] at h1
    exact zero_ne_one h1
  rw [← hinv, Matrix.mul_nonsing_inv M hdet]

private theorem qsp_seq_snoc (m : ℕ) (ψ : Fin m → ℝ) (φ : ℝ) (θ : ℝ) :
    qspSeq (m + 1) (Fin.snoc (α := fun _ => ℝ) ψ φ) θ = R φ θ * qspSeq m ψ θ := by
  unfold qspSeq
  have hlist : List.ofFn (fun k : Fin (m + 1) => R (Fin.snoc (α := fun _ => ℝ) ψ φ k) θ) =
      List.ofFn (fun k : Fin m => R (ψ k) θ) ++ [R φ θ] := by
    refine List.ext_getElem ?_ ?_
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with h
      · have : (⟨i, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, h⟩ := rfl
        rw [this, Fin.snoc_castSucc]
      · have hi : i = m := by simp at hi1; omega
        have : (⟨i, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hi
        rw [this, Fin.snoc_last]
        simp [hi]
  rw [hlist, List.reverse_append, List.reverse_singleton, List.prod_append, List.prod_singleton]

private theorem qsp_ev_synthesis : ∀ (n : ℕ) (c : ℕ → QubitMatrix),
    (∀ θ, star (qsp_ev n c θ) * qsp_ev n c θ = 1) →
    (∀ j ≤ n, c (n - j) = sigmaZ * c j * sigmaZ) →
    qsp_ev n c 0 = 1 →
    ∃ φ : Fin n → ℝ, ∀ θ, qspSeq n φ θ = qsp_ev n c θ := by
  intro n
  induction n with
  | zero =>
    intro c _ _ h0
    refine ⟨Fin.elim0, fun θ => ?_⟩
    simp only [qspSeq, List.ofFn_zero, List.reverse_nil, List.prod_nil]
    have hc0 : c 0 = 1 := by simpa [qsp_ev, qsp_E_at_zero] using h0
    simp [qsp_ev, qsp_E_zero_left, hc0]
  | succ m ih =>
    intro c hU hsym h0
    have hU' : ∀ θ, qsp_ev (m + 1) c θ * star (qsp_ev (m + 1) c θ) = 1 := fun θ =>
      qsp_mul_star_eq_one (hU θ)
    have hc0_eq : c 0 = sigmaZ * c (m + 1) * sigmaZ := by simpa using hsym (m + 1) le_rfl
    have h1 : star (c (m + 1)) * sigmaZ * c (m + 1) = 0 := by
      have h := qsp_unit_coeff (m + 1) (Nat.succ_pos m) c hU
      rw [hc0_eq] at h
      calc star (c (m + 1)) * sigmaZ * c (m + 1)
          = (star (c (m + 1)) * (sigmaZ * c (m + 1) * sigmaZ)) * sigmaZ := by
            simp only [mul_assoc, qsp_ZZ, mul_one]
        _ = 0 * sigmaZ := by rw [h]
        _ = 0 := zero_mul _
    have h2 : c (m + 1) * sigmaZ * star (c (m + 1)) = 0 := by
      have h := qsp_unit_coeff' (m + 1) (Nat.succ_pos m) c hU'
      rw [hc0_eq] at h
      calc c (m + 1) * sigmaZ * star (c (m + 1))
          = sigmaZ * ((sigmaZ * c (m + 1) * sigmaZ) * star (c (m + 1))) := by
            simp only [← mul_assoc, qsp_ZZ, one_mul]
        _ = sigmaZ * 0 := by rw [h]
        _ = 0 := mul_zero _
    obtain ⟨φ, hP⟩ := qsp_exists_phase (c (m + 1)) h1 h2
    let c' : ℕ → QubitMatrix := fun j => (1 - qsp_Pi φ) * c (j + 1) + qsp_Pi φ * c j
    have hpeel : ∀ θ, qsp_ev (m + 1) c θ = R φ θ * qsp_ev m c' θ :=
      qsp_peel m c φ hsym hP
    have hinv : ∀ θ, qsp_ev m c' θ = star (R φ θ) * qsp_ev (m + 1) c θ := fun θ => by
      rw [hpeel θ, ← mul_assoc, qsp_R_unitary, one_mul]
    have hU_next : ∀ θ, star (qsp_ev m c' θ) * qsp_ev m c' θ = 1 := fun θ => by
      have hR' : R φ θ * star (R φ θ) = 1 := qsp_mul_star_eq_one (qsp_R_unitary φ θ)
      rw [hinv θ, star_mul, star_star]
      calc star (qsp_ev (m + 1) c θ) * R φ θ * (star (R φ θ) * qsp_ev (m + 1) c θ)
          = star (qsp_ev (m + 1) c θ) * (R φ θ * star (R φ θ)) * qsp_ev (m + 1) c θ := by
            simp only [mul_assoc]
        _ = star (qsp_ev (m + 1) c θ) * qsp_ev (m + 1) c θ := by rw [hR', mul_one]
        _ = 1 := hU θ
    have hsym_next : ∀ j ≤ m, c' (m - j) = sigmaZ * c' j * sigmaZ := by
      intro j hj
      dsimp only [c']
      have h1' : m - j + 1 = m + 1 - j := by omega
      have h2' : m - j = m + 1 - (j + 1) := by omega
      rw [h1', h2', hsym j (by omega), hsym (j + 1) (by omega)]
      simp only [mul_add, add_mul, ← mul_assoc, qsp_ZPi, qsp_PiZ]
      abel
    have h0_next : qsp_ev m c' 0 = 1 := by
      rw [hinv 0, qsp_R_zero, star_one, h0, one_mul]
    obtain ⟨ψ, hψ⟩ := ih c' hU_next hsym_next h0_next
    refine ⟨Fin.snoc (α := fun _ => ℝ) ψ φ, fun θ => ?_⟩
    rw [qsp_seq_snoc, hψ θ, hpeel θ]

private theorem qsp_sum_centered {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ j ∈ range (2 * M + 1), f j = f M + ∑ k ∈ Icc 1 M, (f (M + k) + f (M - k)) := by
  have hsplit1 : ∑ j ∈ range (2 * M + 1), f j =
      (∑ j ∈ range M, f j) + f M + ∑ j ∈ Ico (M + 1) (2 * M + 1), f j := by
    have h1 : range (2 * M + 1) = range (M + 1) ∪ Ico (M + 1) (2 * M + 1) := by
      ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range (M + 1)) (Ico (M + 1) (2 * M + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_range, mem_Ico] at hx1 hx2; omega
    rw [h1, Finset.sum_union hd, Finset.sum_range_succ]
  have hleft : ∑ j ∈ range M, f j = ∑ k ∈ Icc 1 M, f (M - k) := by
    refine Finset.sum_bij (fun j _ => M - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 h; simp only [mem_range] at hj1 hj2; omega
    · intro k hk; refine ⟨M - k, ?_, ?_⟩
      · simp only [mem_Icc, mem_range] at hk ⊢; omega
      · simp only [mem_Icc] at hk; omega
    · intro j hj; simp only [mem_range] at hj; congr 1; omega
  have hright : ∑ j ∈ Ico (M + 1) (2 * M + 1), f j = ∑ k ∈ Icc 1 M, f (M + k) := by
    refine Finset.sum_bij (fun j _ => j - M) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Ico, mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 h; simp only [mem_Ico] at hj1 hj2; omega
    · intro k hk; refine ⟨M + k, ?_, ?_⟩
      · simp only [mem_Icc, mem_Ico] at hk ⊢; omega
      · omega
    · intro j hj; simp only [mem_Ico] at hj; congr 1; omega
  rw [hsplit1, hleft, hright, Finset.sum_add_distrib]
  abel

private theorem qsp_E_two_add (k : ℕ) (θ : ℝ) :
    qsp_E (2 * (k : ℤ)) θ + qsp_E (-(2 * (k : ℤ))) θ = 2 * ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
  unfold qsp_E
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : ((2 * (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) / 2 * I = ((k : ℝ) * θ : ℂ) * I := by
    push_cast; ring
  have h2 : ((-(2 * (k : ℤ)) : ℤ) : ℂ) * (θ : ℂ) / 2 * I = -(((k : ℝ) * θ : ℂ) * I) := by
    push_cast; ring
  rw [h1, h2]
  push_cast
  rw [neg_mul]
  ring

private theorem qsp_E_two_sub (k : ℕ) (θ : ℝ) :
    qsp_E (2 * (k : ℤ)) θ - qsp_E (-(2 * (k : ℤ))) θ = 2 * I * ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) := by
  unfold qsp_E
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : ((2 * (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) / 2 * I = ((k : ℝ) * θ : ℂ) * I := by
    push_cast; ring
  have h2 : ((-(2 * (k : ℤ)) : ℤ) : ℂ) * (θ : ℂ) / 2 * I = -(((k : ℝ) * θ : ℂ) * I) := by
    push_cast; ring
  rw [h1, h2]
  have h2I : (2 * I : ℂ) ≠ 0 := by simp
  push_cast
  field_simp [h2I]
  linear_combination (cexp ((k : ℂ) * θ * I) - cexp (-((k : ℂ) * θ * I))) * Complex.I_sq

private theorem qsp_ZXZ : sigmaZ * sigmaX * sigmaZ = -sigmaX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaX, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem qsp_ZYZ : sigmaZ * sigmaY * sigmaZ = -sigmaY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaY, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem qsp_pauli_unitary (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    let U : QubitMatrix := (a : ℂ) • 1 + (I * (b : ℂ)) • sigmaZ +
      (I * (c : ℂ)) • sigmaX + (I * (d : ℂ)) • sigmaY
    star U * U = 1 := by
  intro U
  have hC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  · linear_combination hC - ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) * Complex.I_sq +
      ((d : ℂ) ^ 2 * (I ^ 2 - 1)) * Complex.I_sq
  · ring
  · ring
  · linear_combination hC - ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) * Complex.I_sq +
      ((d : ℂ) ^ 2 * (I ^ 2 - 1)) * Complex.I_sq

private theorem qsp_synthesis_even (M : ℕ) (A B C D : ℝ → ℝ)
    (hA : IsCosSeries M A) (hB : IsCosSeries M B)
    (hC : IsSinSeries M C) (hD : IsSinSeries M D)
    (hA0 : A 0 = 1) (hB0 : B 0 = 0)
    (hunit : ∀ θ, (A θ) ^ 2 + (B θ) ^ 2 + (C θ) ^ 2 + (D θ) ^ 2 = 1) :
    ∃ φ : Fin (2 * M) → ℝ, ∀ θ,
      qspSeq (2 * M) φ θ =
        (A θ : ℂ) • (1 : QubitMatrix) + (I * (B θ : ℂ)) • sigmaZ +
        (I * (C θ : ℂ)) • sigmaX + (I * (D θ : ℂ)) • sigmaY := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨cs, hcs⟩ := hC
  obtain ⟨ds, hds⟩ := hD
  let coeff : ℕ → QubitMatrix := fun j =>
    if j = M then
      (a 0 : ℂ) • (1 : QubitMatrix) + (I * (b 0 : ℂ)) • sigmaZ
    else if M < j then
      let k := j - M
      ((a k / 2 : ℝ) : ℂ) • (1 : QubitMatrix) + (I * ((b k / 2 : ℝ) : ℂ)) • sigmaZ +
      ((cs k / 2 : ℝ) : ℂ) • sigmaX + ((ds k / 2 : ℝ) : ℂ) • sigmaY
    else
      let k := M - j
      ((a k / 2 : ℝ) : ℂ) • (1 : QubitMatrix) + (I * ((b k / 2 : ℝ) : ℂ)) • sigmaZ -
      ((cs k / 2 : ℝ) : ℂ) • sigmaX - ((ds k / 2 : ℝ) : ℂ) • sigmaY
  have hev : ∀ θ, qsp_ev (2 * M) coeff θ =
      (A θ : ℂ) • (1 : QubitMatrix) + (I * (B θ : ℂ)) • sigmaZ +
      (I * (C θ : ℂ)) • sigmaX + (I * (D θ : ℂ)) • sigmaY := by
    intro θ
    unfold qsp_ev
    rw [qsp_sum_centered]
    have hM : qsp_E (2 * (M : ℤ) - ((2 * M : ℕ) : ℤ)) θ • coeff M =
        (a 0 : ℂ) • (1 : QubitMatrix) + (I * (b 0 : ℂ)) • sigmaZ := by
      have he0 : 2 * (M : ℤ) - ((2 * M : ℕ) : ℤ) = 0 := by omega
      rw [he0, qsp_E_zero_left, one_smul]
      simp [coeff]
    have hpair : ∀ k ∈ Icc 1 M,
        qsp_E (2 * ((M + k : ℕ) : ℤ) - ((2 * M : ℕ) : ℤ)) θ • coeff (M + k) +
        qsp_E (2 * ((M - k : ℕ) : ℤ) - ((2 * M : ℕ) : ℤ)) θ • coeff (M - k) =
        ((a k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) • (1 : QubitMatrix) +
        (I * ((b k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaZ +
        (I * ((cs k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaX +
        (I * ((ds k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaY := by
      intro k hk
      simp only [mem_Icc] at hk
      have he1 : 2 * ((M + k : ℕ) : ℤ) - ((2 * M : ℕ) : ℤ) = 2 * (k : ℤ) := by omega
      have he2 : 2 * ((M - k : ℕ) : ℤ) - ((2 * M : ℕ) : ℤ) = -(2 * (k : ℤ)) := by omega
      have hc1 : coeff (M + k) =
          ((a k / 2 : ℝ) : ℂ) • (1 : QubitMatrix) + (I * ((b k / 2 : ℝ) : ℂ)) • sigmaZ +
          ((cs k / 2 : ℝ) : ℂ) • sigmaX + ((ds k / 2 : ℝ) : ℂ) • sigmaY := by
        dsimp only [coeff]
        rw [if_neg (by omega), if_pos (by omega)]
        simp
      have hc2 : coeff (M - k) =
          ((a k / 2 : ℝ) : ℂ) • (1 : QubitMatrix) + (I * ((b k / 2 : ℝ) : ℂ)) • sigmaZ -
          ((cs k / 2 : ℝ) : ℂ) • sigmaX - ((ds k / 2 : ℝ) : ℂ) • sigmaY := by
        dsimp only [coeff]
        rw [if_neg (by omega), if_neg (by omega)]
        have : M - (M - k) = k := by omega
        simp [this]
      rw [he1, he2, hc1, hc2]
      set eP := qsp_E (2 * (k : ℤ)) θ
      set eM := qsp_E (-(2 * (k : ℤ))) θ
      have hadd : eP + eM = 2 * ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := qsp_E_two_add k θ
      have hsub : eP - eM = 2 * I * ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) := qsp_E_two_sub k θ
      simp only [smul_add, smul_sub, smul_smul]
      have s1 : (eP * ((a k / 2 : ℝ) : ℂ)) • (1 : QubitMatrix) +
          (eM * ((a k / 2 : ℝ) : ℂ)) • (1 : QubitMatrix) =
          ((a k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) • (1 : QubitMatrix) := by
        rw [← add_smul]; congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        linear_combination ((a k : ℂ) / 2) * hadd
      have s2 : (eP * (I * ((b k / 2 : ℝ) : ℂ))) • sigmaZ +
          (eM * (I * ((b k / 2 : ℝ) : ℂ))) • sigmaZ =
          (I * ((b k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaZ := by
        rw [← add_smul]; congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        linear_combination (I * (b k : ℂ) / 2) * hadd
      have s3 : (eP * ((cs k / 2 : ℝ) : ℂ)) • sigmaX -
          (eM * ((cs k / 2 : ℝ) : ℂ)) • sigmaX =
          (I * ((cs k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaX := by
        rw [← sub_smul]; congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        linear_combination ((cs k : ℂ) / 2) * hsub
      have s4 : (eP * ((ds k / 2 : ℝ) : ℂ)) • sigmaY -
          (eM * ((ds k / 2 : ℝ) : ℂ)) • sigmaY =
          (I * ((ds k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) • sigmaY := by
        rw [← sub_smul]; congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        linear_combination ((ds k : ℂ) / 2) * hsub
      rw [← s1, ← s2, ← s3, ← s4]
      abel
    rw [hM, Finset.sum_congr rfl hpair]
    simp only [Finset.sum_add_distrib, ← Finset.sum_smul]
    have hcos_sum : ∀ f : ℕ → ℝ,
        (f 0 : ℂ) + ∑ k ∈ Icc 1 M, ((f k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) =
        ((∑ k ∈ range (M + 1), f k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
      intro f
      suffices hR : f 0 + ∑ k ∈ Icc 1 M, f k * Real.cos ((k : ℝ) * θ) =
          ∑ k ∈ range (M + 1), f k * Real.cos ((k : ℝ) * θ) by
        rw [← hR]; simp
      rw [Finset.sum_range_succ']
      have hIcc : ∑ k ∈ range M, f (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
          ∑ k ∈ Icc 1 M, f k * Real.cos ((k : ℝ) * θ) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro k hk; refine ⟨k - 1, ?_, ?_⟩
          · simp only [mem_Icc, mem_range] at hk ⊢; omega
          · simp only [mem_Icc] at hk; omega
        · intro k _; rfl
      rw [hIcc]
      simp [add_comm]
    have hA' : ((a 0 : ℂ) + ∑ k ∈ Icc 1 M, ((a k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) = (A θ : ℂ) := by
      rw [ha θ, hcos_sum a]
    have hB' : (I * (b 0 : ℂ) + ∑ k ∈ Icc 1 M, I * ((b k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) =
        I * (B θ : ℂ) := by
      rw [← Finset.mul_sum, ← mul_add, hcos_sum b, ← hb θ]
    have hC' : (∑ k ∈ Icc 1 M, I * ((cs k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) = I * (C θ : ℂ) := by
      rw [← Finset.mul_sum, hcs θ]; push_cast; rfl
    have hD' : (∑ k ∈ Icc 1 M, I * ((ds k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) = I * (D θ : ℂ) := by
      rw [← Finset.mul_sum, hds θ]; push_cast; rfl
    rw [← hA', ← hB', ← hC', ← hD', add_smul, add_smul]
    abel
  have hU : ∀ θ, star (qsp_ev (2 * M) coeff θ) * qsp_ev (2 * M) coeff θ = 1 := fun θ => by
    rw [hev θ]
    exact qsp_pauli_unitary (A θ) (B θ) (C θ) (D θ) (hunit θ)
  have hsym : ∀ j ≤ 2 * M, coeff (2 * M - j) = sigmaZ * coeff j * sigmaZ := by
    intro j hj
    dsimp only [coeff]
    by_cases hjM : j = M
    · rw [hjM]
      have h2 : 2 * M - M = M := by omega
      rw [if_pos h2, if_pos rfl]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, qsp_ZZ, one_mul]
    · by_cases hlt : M < j
      · have h1' : 2 * M - j ≠ M := by omega
        have h2' : ¬ M < 2 * M - j := by omega
        have hk : M - (2 * M - j) = j - M := by omega
        rw [if_neg h1', if_neg h2', if_neg hjM, if_pos hlt, hk]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
          qsp_ZZ, one_mul, qsp_ZXZ, qsp_ZYZ, smul_neg]
        abel
      · have h1' : 2 * M - j ≠ M := by omega
        have h2' : M < 2 * M - j := by omega
        have hk : 2 * M - j - M = M - j := by omega
        rw [if_neg h1', if_pos h2', if_neg hjM, if_neg hlt, hk]
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
          qsp_ZZ, one_mul, qsp_ZXZ, qsp_ZYZ, smul_neg, sub_neg_eq_add]
  have hC0 : C 0 = 0 := by rw [hcs 0]; simp
  have hD0 : D 0 = 0 := by rw [hds 0]; simp
  have h0 : qsp_ev (2 * M) coeff 0 = 1 := by
    rw [hev 0, hA0, hB0, hC0, hD0]
    simp
  obtain ⟨φ, hφ⟩ := qsp_ev_synthesis (2 * M) coeff hU hsym h0
  exact ⟨φ, fun θ => by rw [hφ θ, hev θ]⟩

section PauliDecomp
open scoped Matrix.Norms.Elementwise

private def qsp_rotationAlgebra : Subalgebra ℚ QubitMatrix where
  carrier := {M | M 1 1 = conj (M 0 0) ∧ M 1 0 = -conj (M 0 1)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change A 1 1 + B 1 1 = _ ∧ A 1 0 + B 1 0 = _
    simp [ha, ha', hb, hb']; ring
  mul_mem' := by
    rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change (A * B) 1 1 = conj ((A * B) 0 0) ∧
      (A * B) 1 0 = -conj ((A * B) 0 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, ha', hb, hb', map_add, map_mul,
      map_neg, conj_conj]
    constructor <;> ring
  algebraMap_mem' q := by
    change algebraMap ℚ QubitMatrix q 1 1 = conj (algebraMap ℚ QubitMatrix q 0 0) ∧
      algebraMap ℚ QubitMatrix q 1 0 = -conj (algebraMap ℚ QubitMatrix q 0 1)
    simp [Matrix.algebraMap_eq_diagonal]

private theorem qsp_rotation_mem (φ θ : ℝ) : R φ θ ∈ qsp_rotationAlgebra := by
  unfold R
  apply NormedSpace.exp_mem (R := ℚ)
  · change IsClosed {M : QubitMatrix | _ ∧ _}
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  · change
      ((-(I * ((θ / 2 : ℝ) : ℂ))) •
        (Real.cos φ • sigmaX + Real.sin φ • sigmaY) : QubitMatrix) 1 1 =
      conj (((-(I * ((θ / 2 : ℝ) : ℂ))) •
        (Real.cos φ • sigmaX + Real.sin φ • sigmaY) : QubitMatrix) 0 0) ∧ _
    simp [sigmaX, sigmaY, Matrix.smul_apply, Complex.real_smul,
      -Complex.ofReal_cos, -Complex.ofReal_sin, map_ofNat]

private theorem qsp_sequence_mem (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    qspSeq N φ θ ∈ qsp_rotationAlgebra := by
  unfold qspSeq
  apply qsp_rotationAlgebra.list_prod_mem
  intro M hM
  rw [List.mem_reverse, List.mem_ofFn] at hM
  obtain ⟨i, rfl⟩ := hM
  exact qsp_rotation_mem (φ i) θ

private theorem qsp_pauli_decomposition (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    let M := qspSeq N φ θ
    M = (compA M : ℂ) • (1 : QubitMatrix) +
      (Complex.I * (compB M : ℂ)) • sigmaZ +
      (Complex.I * (compC M : ℂ)) • sigmaX +
      (Complex.I * (compD M : ℂ)) • sigmaY := by
  dsimp only
  generalize hM : qspSeq N φ θ = M
  have h := qsp_sequence_mem N φ θ
  rw [hM] at h
  change M 1 1 = conj (M 0 0) ∧ M 1 0 = -conj (M 0 1) at h
  obtain ⟨hd, ho⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compA, compB, compC, compD, sigmaX, sigmaY, sigmaZ, hd, ho,
      Complex.ext_iff, Complex.div_re, Complex.normSq_apply, Complex.mul_im, Complex.mul_re] <;>
    constructor <;> ring_nf <;> simp [Complex.ofReal_im]

end PauliDecomp

private theorem qsp_comp_of_pauli (M : QubitMatrix) (a b c d : ℝ)
    (h : M = (a : ℂ) • (1 : QubitMatrix) + (I * (b : ℂ)) • sigmaZ +
      (I * (c : ℂ)) • sigmaX + (I * (d : ℂ)) • sigmaY) :
    compA M = a ∧ compC M = c := by
  subst h
  constructor
  · unfold compA
    simp [sigmaX, sigmaY, sigmaZ]
  · unfold compC
    simp [sigmaX, sigmaY, sigmaZ]
    have h1 : (I * (c : ℂ) + -(I * (d : ℂ) * I) + (I * (c : ℂ) + I * (d : ℂ) * I)) / (2 * I) =
        (c : ℂ) := by
      have h2I : (2 * I : ℂ) ≠ 0 := by simp
      field_simp [h2I]; ring
    rw [h1]; simp

private theorem qsp_unitary_plus_norm_le_one (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ)
    (hU : star (qspSeq N φ θ) * qspSeq N φ θ = 1) :
    ‖(compA (qspSeq N φ θ) : ℂ) + (compC (qspSeq N φ θ) : ℂ) * I‖ ≤ 1 := by
  have hM := qsp_pauli_decomposition N φ θ
  dsimp only at hM
  generalize qspSeq N φ θ = M at hM hU ⊢
  set a := compA M
  set b := compB M
  set c := compC M
  set d := compD M
  have h00 := congrArg (fun X : QubitMatrix => X 0 0) hU
  rw [hM] at h00
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, sigmaX, sigmaY, sigmaZ, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, mul_one, mul_zero, add_zero, if_true] at h00
  have hre := congrArg Complex.re h00
  simp [Complex.mul_re, Complex.mul_im] at hre
  have hsq : a ^ 2 + c ^ 2 ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg d]
  have hn2 : ‖(a : ℂ) + (c : ℂ) * I‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [sq] using hsq
  nlinarith [norm_nonneg ((a : ℂ) + (c : ℂ) * I)]


private theorem qsp_seq_laurent :
    ∀ (n : ℕ) (φ : Fin n → ℝ), ∃ c : ℕ → QubitMatrix,
      ∀ θ : ℝ, qspSeq n φ θ = qsp_ev n c θ := by
  intro n
  induction n with
  | zero =>
    intro φ
    exact ⟨fun _ => 1, fun θ => by simp [qspSeq, qsp_ev, qsp_E_zero_left]⟩
  | succ n ih =>
    intro φ
    let ψ := Fin.init φ
    let ω := φ (Fin.last n)
    obtain ⟨a, ha⟩ := ih ψ
    let P := qsp_Pi ω
    let c (j : ℕ) := (if j < n + 1 then P * a j else 0) +
      if j = 0 then 0 else (1 - P) * a (j - 1)
    refine ⟨c, fun θ => ?_⟩
    have hsnoc : Fin.snoc (α := fun _ => ℝ) ψ ω = φ := Fin.snoc_init_self _
    rw [← hsnoc, qsp_seq_snoc, ha θ, qsp_R_eq]
    change (qsp_E (-1) θ • P + qsp_E 1 θ • (1 - P)) * _ = _
    unfold qsp_ev
    rw [Finset.mul_sum]
    have hmul (j : ℕ) :
        (qsp_E (-1) θ • P + qsp_E 1 θ • (1 - P)) *
          (qsp_E (2 * (j : ℤ) - n) θ • a j) =
        qsp_E (2 * (j : ℤ) - ((n + 1 : ℕ) : ℤ)) θ • (P * a j) +
          qsp_E (2 * ((j + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) θ • ((1 - P) * a j) := by
      have e1 : qsp_E (-1) θ * qsp_E (2 * (j : ℤ) - n) θ =
          qsp_E (2 * (j : ℤ) - ((n + 1 : ℕ) : ℤ)) θ := by
        rw [qsp_E_add]; congr 1; push_cast; ring
      have e2 : qsp_E 1 θ * qsp_E (2 * (j : ℤ) - n) θ =
          qsp_E (2 * ((j + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) θ := by
        rw [qsp_E_add]; congr 1; push_cast; ring
      rw [add_mul, smul_mul_smul_comm, smul_mul_smul_comm, e1, e2]
    let e (j : ℕ) := qsp_E (2 * (j : ℤ) - ((n + 1 : ℕ) : ℤ)) θ
    have hfirst : (∑ j ∈ range (n + 1 + 1), e j • (if j < n + 1 then P * a j else 0)) =
        ∑ j ∈ range (n + 1), e j • (P * a j) := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, smul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_pos (mem_range.mp hj)]
    have hsecond : (∑ j ∈ range (n + 1 + 1), e j •
        (if j = 0 then 0 else (1 - P) * a (j - 1))) =
        ∑ j ∈ range (n + 1), e (j + 1) • ((1 - P) * a j) := by
      rw [Finset.sum_range_succ']
      simp
    simp_rw [hmul]
    rw [Finset.sum_add_distrib]
    change (∑ j ∈ range (n + 1), e j • (P * a j)) +
      (∑ j ∈ range (n + 1), e (j + 1) • ((1 - P) * a j)) =
      ∑ j ∈ range (n + 1 + 1), e j • c j
    rw [← hfirst, ← hsecond, ← Finset.sum_add_distrib]
    simp only [c, smul_add]

private theorem qsp_E_neg_theta (k : ℤ) (θ : ℝ) : qsp_E k (-θ) = qsp_E (-k) θ := by
  unfold qsp_E
  congr 1
  push_cast
  ring

private theorem qsp_rotation_symm (φ θ : ℝ) :
    R φ (-θ) = sigmaZ * R φ θ * sigmaZ := by
  have hP : sigmaZ * qsp_Pi φ * sigmaZ = 1 - qsp_Pi φ := by
    rw [← qsp_ZPi, mul_assoc, qsp_ZZ, mul_one]
  have hP' : sigmaZ * (1 - qsp_Pi φ) * sigmaZ = qsp_Pi φ := by
    rw [mul_sub, sub_mul, mul_one, hP, qsp_ZZ, sub_sub_cancel]
  rw [qsp_R_eq, qsp_R_eq, qsp_E_neg_theta, qsp_E_neg_theta, neg_neg]
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hP, hP']
  exact add_comm _ _

private theorem qsp_sequence_symm :
    ∀ (n : ℕ) (φ : Fin n → ℝ) (θ : ℝ),
      qspSeq n φ (-θ) = sigmaZ * qspSeq n φ θ * sigmaZ := by
  intro n
  induction n with
  | zero =>
    intro φ θ
    simp [qspSeq, qsp_ZZ]
  | succ n ih =>
    intro φ θ
    let ψ := Fin.init φ
    let ω := φ (Fin.last n)
    have hsnoc : Fin.snoc (α := fun _ => ℝ) ψ ω = φ := Fin.snoc_init_self _
    rw [← hsnoc, qsp_seq_snoc, qsp_seq_snoc, qsp_rotation_symm, ih]
    calc _ = sigmaZ * R ω θ * (sigmaZ * sigmaZ) * qspSeq n ψ θ * sigmaZ := by noncomm_ring
      _ = _ := by rw [qsp_ZZ, mul_one, mul_assoc sigmaZ]

private theorem qsp_sequence_zero :
    ∀ (n : ℕ) (φ : Fin n → ℝ), qspSeq n φ 0 = 1 := by
  intro n
  induction n with
  | zero => simp [qspSeq]
  | succ n ih =>
    intro φ
    have hs : Fin.snoc (α := fun _ => ℝ) (Fin.init φ) (φ (Fin.last n)) = φ :=
      Fin.snoc_init_self _
    rw [← hs, qsp_seq_snoc, qsp_R_zero, one_mul, ih]

private def qsp_entries (i j k l : Fin 2) (z : ℂ) : QubitMatrix →ₗ[ℂ] ℂ where
  toFun M := (M i j + M k l) * z
  map_add' X Y := by simp [Matrix.add_apply]; ring
  map_smul' a X := by simp [Matrix.smul_apply, smul_eq_mul]; ring

private abbrev qsp_Aproj := qsp_entries 0 0 1 1 (2 : ℂ)⁻¹
private abbrev qsp_Cproj := qsp_entries 0 1 1 0 (2 * I)⁻¹

private theorem qsp_Aproj_re (M : QubitMatrix) : (qsp_Aproj M).re = compA M := rfl
private theorem qsp_Cproj_re (M : QubitMatrix) : (qsp_Cproj M).re = compC M := rfl

private theorem qsp_Aproj_symm (M : QubitMatrix) :
    qsp_Aproj (sigmaZ * M * sigmaZ) = qsp_Aproj M := by
  change ((_ + _) : ℂ) * (2 : ℂ)⁻¹ = (M 0 0 + M 1 1) * (2 : ℂ)⁻¹
  simp [sigmaZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem qsp_Cproj_symm (M : QubitMatrix) :
    qsp_Cproj (sigmaZ * M * sigmaZ) = -qsp_Cproj M := by
  change ((_ + _) : ℂ) * (2 * I)⁻¹ = -((M 0 1 + M 1 0) * ((2 : ℂ) * I)⁻¹)
  simp [sigmaZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

private theorem qsp_proj_fourier (M : ℕ) (φ : Fin (2 * M) → ℝ) (c : ℕ → QubitMatrix)
    (hc : ∀ θ, qspSeq (2 * M) φ θ = qsp_ev (2 * M) c θ)
    (L : QubitMatrix →ₗ[ℂ] ℂ) (θ : ℝ) :
    (L (qspSeq (2 * M) φ θ)).re =
      ∑ j ∈ range (2 * M + 1), ((L (c j)).re * Real.cos (((j : ℝ) - M) * θ) -
        (L (c j)).im * Real.sin (((j : ℝ) - M) * θ)) := by
  rw [hc θ]
  simp only [qsp_ev, map_sum, map_smul, smul_eq_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : qsp_E (2 * (j : ℤ) - ((2 * M : ℕ) : ℤ)) θ =
      Complex.exp (((((j : ℝ) - M) * θ : ℝ) : ℂ) * I) := by
    unfold qsp_E
    congr 1
    push_cast
    ring
  rw [he, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

private theorem qsp_re_even_series (M : ℕ) (φ : Fin (2 * M) → ℝ) (c : ℕ → QubitMatrix)
    (hc : ∀ θ, qspSeq (2 * M) φ θ = qsp_ev (2 * M) c θ) :
    IsCosSeries M (fun θ => compA (qspSeq (2 * M) φ θ)) := by
  let w (j : ℕ) := (qsp_Aproj (c j)).re
  let coeff (k : ℕ) := if k = 0 then w M else w (M + k) + w (M - k)
  refine ⟨coeff, fun θ => ?_⟩
  have hp := qsp_proj_fourier M φ c hc qsp_Aproj θ
  have hn := qsp_proj_fourier M φ c hc qsp_Aproj (-θ)
  have hn' : (qsp_Aproj (qspSeq (2 * M) φ (-θ))).re =
      (qsp_Aproj (qspSeq (2 * M) φ θ)).re := by
    rw [qsp_sequence_symm, qsp_Aproj_symm]
  rw [hn'] at hn
  simp only [mul_neg, Real.cos_neg, Real.sin_neg, mul_neg, sub_neg_eq_add] at hn
  have havg : (qsp_Aproj (qspSeq (2 * M) φ θ)).re =
      ∑ j ∈ range (2 * M + 1), w j * Real.cos (((j : ℝ) - M) * θ) := by
    have hsum : _ = 2 * ∑ j ∈ range (2 * M + 1), w j * Real.cos (((j : ℝ) - M) * θ) :=
      calc
        _ = _ := (congrArg₂ (· + ·) hp hn)
        _ = _ := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [w]
          ring
    linarith only [hsum]
  dsimp only
  rw [← qsp_Aproj_re, havg, qsp_sum_centered, Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, coeff, ↓reduceIte, Nat.cast_zero, zero_mul, Real.cos_zero,
    sub_self, mul_one, add_comm (∑ _ ∈ _, _) (w M)]
  congr 1
  rw [show ∑ k ∈ range M, (w (M + (k + 1)) + w (M - (k + 1))) *
      Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
      ∑ k ∈ Icc 1 M, (w (M + k) + w (M - k)) * Real.cos ((k : ℝ) * θ) by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
    · intro i _ j _ h; omega
    · intro k hk; refine ⟨k - 1, ?_, ?_⟩
      · simp only [mem_range, mem_Icc] at hk ⊢; omega
      · simp only [mem_Icc] at hk; omega
    · intro k _; rfl]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := (mem_Icc.mp hk).2
  rw [Nat.cast_add, Nat.cast_sub hk']
  rw [show ((M : ℝ) + k - M) * θ = (k : ℝ) * θ by ring,
    show ((M : ℝ) - k - M) * θ = -((k : ℝ) * θ) by ring, Real.cos_neg]
  ring

private theorem qsp_re_odd_series (M : ℕ) (φ : Fin (2 * M) → ℝ) (c : ℕ → QubitMatrix)
    (hc : ∀ θ, qspSeq (2 * M) φ θ = qsp_ev (2 * M) c θ) :
    IsSinSeries M (fun θ => compC (qspSeq (2 * M) φ θ)) := by
  let w (j : ℕ) := -(qsp_Cproj (c j)).im
  refine ⟨fun k => w (M + k) - w (M - k), fun θ => ?_⟩
  have hp := qsp_proj_fourier M φ c hc qsp_Cproj θ
  have hn := qsp_proj_fourier M φ c hc qsp_Cproj (-θ)
  have hn' : (qsp_Cproj (qspSeq (2 * M) φ (-θ))).re =
      -(qsp_Cproj (qspSeq (2 * M) φ θ)).re := by
    rw [qsp_sequence_symm, qsp_Cproj_symm, Complex.neg_re]
  rw [hn'] at hn
  simp only [mul_neg, Real.cos_neg, Real.sin_neg, mul_neg, sub_neg_eq_add] at hn
  have havg : (qsp_Cproj (qspSeq (2 * M) φ θ)).re =
      ∑ j ∈ range (2 * M + 1), w j * Real.sin (((j : ℝ) - M) * θ) := by
    have hsum : _ = 2 * ∑ j ∈ range (2 * M + 1), w j * Real.sin (((j : ℝ) - M) * θ) :=
      calc
        _ = _ := (congrArg₂ (· - ·) hp hn)
        _ = _ := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [w]
          ring
    linarith only [hsum]
  dsimp only
  rw [← qsp_Cproj_re, havg, qsp_sum_centered]
  simp only [sub_self, zero_mul, Real.sin_zero, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := (mem_Icc.mp hk).2
  rw [Nat.cast_add, Nat.cast_sub hk']
  rw [show ((M : ℝ) + k - M) * θ = (k : ℝ) * θ by ring,
    show ((M : ℝ) - k - M) * θ = -((k : ℝ) * θ) by ring, Real.sin_neg]
  ring

theorem solution (N : ℕ) (hN : 0 < N) (hNeven : Even N)
    (A C : ℝ → ℝ) :
    (∃ φ : Fin N → ℝ, ∀ θ : ℝ,
      compA (qspSeq N φ θ) = A θ ∧ compC (qspSeq N φ θ) = C θ) ↔
    (∀ θ : ℝ, A θ ^ 2 + C θ ^ 2 ≤ 1) ∧
      A 0 = 1 ∧ IsCosSeries (N / 2) A ∧ IsSinSeries (N / 2) C := by
  obtain ⟨M, hM⟩ := hNeven
  have hN' : N = 2 * M := by omega
  rw [hN']
  rw [show 2 * M / 2 = M by omega]
  constructor
  · rintro ⟨φ, hφ⟩
    have hA : (fun θ => compA (qspSeq (2 * M) φ θ)) = A := funext fun θ => (hφ θ).1
    have hC : (fun θ => compC (qspSeq (2 * M) φ θ)) = C := funext fun θ => (hφ θ).2
    obtain ⟨c, hc⟩ := qsp_seq_laurent (2 * M) φ
    refine ⟨fun θ => ?_, ?_, hA ▸ qsp_re_even_series M φ c hc, hC ▸ qsp_re_odd_series M φ c hc⟩
    · have hn := qsp_unitary_plus_norm_le_one (2 * M) φ θ (qsp_seq_unitary (2 * M) φ θ)
      rw [(hφ θ).1, (hφ θ).2] at hn
      have hsq : ‖(A θ : ℂ) + (C θ : ℂ) * I‖ ^ 2 = A θ ^ 2 + C θ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      nlinarith only [hn, hsq, norm_nonneg ((A θ : ℂ) + (C θ : ℂ) * I)]
    · rw [← (hφ 0).1, qsp_sequence_zero]
      norm_num [compA]
  · rintro ⟨hunit, hA0, hA, hC⟩
    obtain ⟨B, D, hB, hD, hBD, hAB0, _⟩ := sos_completion M A C hA hC hunit
    have hB0 : B 0 = 0 := by rw [hA0] at hAB0; nlinarith
    obtain ⟨φ, hφ⟩ := qsp_synthesis_even M A B C D hA hB hC hD hA0 hB0 hBD
    exact ⟨φ, fun θ => qsp_comp_of_pauli _ _ _ _ _ (hφ θ)⟩


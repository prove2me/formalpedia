-- Prove2me | solution 2 for QTimeLock.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:15:36.044577+00:00
-- url     : https://prove2.me/submissions/96385df8-491c-4b14-98df-97a499cb71e9

import Mathlib
import Definitions.hex_0d.hex_c8.Def_QTimeLock_Grover

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QTimeLock.Eq3

theorem outer_mulVec {κ : Type} [Fintype κ] (u v w : κ → ℂ) :
    outer u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [outer, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem reflAbout_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (v w : κ → ℂ) :
    reflAbout v *ᵥ w = (2 * (star v ⬝ᵥ w)) • v - w := by
  simp [reflAbout, Matrix.sub_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

theorem markRefl_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    markRefl s *ᵥ w = w - (2 * (star (ket s) ⬝ᵥ w)) • ket s := by
  simp [markRefl, Matrix.sub_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

theorem ket_dot {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    star (ket s) ⬝ᵥ w = w s := by
  simp [dotProduct, ket]

theorem init_dot_ket (N : ℕ) (s : Fin N) (θ : ℝ) :
    star (initState (Fin N) θ) ⬝ᵥ ket (some s) = (Real.sin θ : ℂ) := by
  simp only [dotProduct, ket, Pi.star_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, initState]
  exact Complex.conj_ofReal _

theorem init_dot_init (N : ℕ) (θ : ℝ) (hN : (N : ℝ) * Real.sin θ ^ 2 ≤ 1) :
    star (initState (Fin N) θ) ⬝ᵥ initState (Fin N) θ = 1 := by
  simp only [dotProduct, Fintype.sum_option, initState, Pi.star_apply, Fintype.card_fin]
  simp only [Complex.star_def, Complex.conj_ofReal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  push_cast; ring

/-- The scalar identity behind one Grover step. -/
theorem scalar_step (x y S C s c : ℂ) (hc : c ≠ 0) (h1 : s ^ 2 + c ^ 2 = 1) :
    S * (y - 2 * s * x) + C * (c⁻¹ * ((1 - 4 * s ^ 2) * x + 2 * s * y - s * (y - 2 * s * x))) =
      (S * (c ^ 2 - s ^ 2) + C * (2 * s * c)) * y +
        (C * (c ^ 2 - s ^ 2) - S * (2 * s * c)) * (c⁻¹ * (x - s * y)) := by
  field_simp
  linear_combination (-(C * x + (S * c + C * s) * y)) * h1


theorem eq3 (N : ℕ) (s : Fin N) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hN : (N : ℝ) * Real.sin θ ^ 2 ≤ 1) (q : ℕ) :
    (reflAbout (initState (Fin N) θ) * markRefl (some s)) ^ q *ᵥ initState (Fin N) θ =
      (Real.sin ((2 * q + 1) * θ) : ℂ) • ket (some s) +
        (Real.cos ((2 * q + 1) * θ) : ℂ) • badVec (Fin N) θ s := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩).ne'
  have hc : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hcos
  have h1 : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  set I := initState (Fin N) θ with hI
  set e : Option (Fin N) → ℂ := ket (some s) with he
  have hIe : star I ⬝ᵥ e = (Real.sin θ : ℂ) := init_dot_ket N s θ
  have hII : star I ⬝ᵥ I = 1 := init_dot_init N θ hN
  have heI : star e ⬝ᵥ I = (Real.sin θ : ℂ) := by rw [he, ket_dot]; rfl
  have hee : star e ⬝ᵥ e = 1 := by rw [he, ket_dot]; simp [ket]
  have hGe : (reflAbout I * markRefl (some s)) *ᵥ e = e - (2 * (Real.sin θ : ℂ)) • I := by
    rw [← Matrix.mulVec_mulVec, markRefl_mulVec, ← he, hee, reflAbout_mulVec]
    ext i
    simp [dotProduct_sub, dotProduct_smul, hIe]
    ring
  have hGI : (reflAbout I * markRefl (some s)) *ᵥ I =
      (1 - 4 * (Real.sin θ : ℂ) ^ 2) • I + (2 * (Real.sin θ : ℂ)) • e := by
    rw [← Matrix.mulVec_mulVec, markRefl_mulVec, ← he, heI, reflAbout_mulVec]
    ext i
    simp [dotProduct_sub, dotProduct_smul, hIe, hII]
    ring
  induction q with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, mul_zero, zero_add, one_mul, badVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← hI, ← he]
    field_simp
    ring
  | succ q ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    have hs : Real.sin ((2 * ((q + 1 : ℕ) : ℝ) + 1) * θ) =
        Real.sin ((2 * q + 1) * θ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
          Real.cos ((2 * q + 1) * θ) * (2 * Real.sin θ * Real.cos θ) := by
      have : (2 * ((q + 1 : ℕ) : ℝ) + 1) * θ = (2 * q + 1) * θ + 2 * θ := by push_cast; ring
      rw [this, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul', ]
    have hcq : Real.cos ((2 * ((q + 1 : ℕ) : ℝ) + 1) * θ) =
        Real.cos ((2 * q + 1) * θ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
          Real.sin ((2 * q + 1) * θ) * (2 * Real.sin θ * Real.cos θ) := by
      have : (2 * ((q + 1 : ℕ) : ℝ) + 1) * θ = (2 * q + 1) * θ + 2 * θ := by push_cast; ring
      rw [this, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul']
    rw [hs, hcq]
    simp only [badVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, ← hI, ← he,
      hGe, hGI]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    exact scalar_step (I i) (e i) _ _ _ _ hc h1

/-- Embedding of a search-space vector into the space with a trivial one-dimensional workspace. -/
def lift {N : ℕ} (w : Option (Fin N) → ℂ) : Option (Fin N) × Fin 1 → ℂ := fun a => w a.1

theorem kron_lift {N : ℕ} (A : Matrix (Option (Fin N)) (Option (Fin N)) ℂ)
    (w : Option (Fin N) → ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ lift w = lift (A *ᵥ w) := by
  ext ⟨a, i⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, lift,
    Matrix.one_apply, Subsingleton.elim i 0]

theorem foldl_const {α β : Type} (f : α → α) (l : List β) (a : α) :
    l.foldl (fun v _ => f v) a = f^[l.length] a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [List.foldl_cons, ih]

theorem outer_conj {κ : Type} (v : κ → ℂ) : (outer v v)ᴴ = outer v v := by
  ext a b
  simp [outer, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]

theorem reflAbout_unitary {κ : Type} [Fintype κ] [DecidableEq κ] (v : κ → ℂ)
    (hv : star v ⬝ᵥ v = 1) : reflAbout v * (reflAbout v)ᴴ = 1 := by
  have hO : outer v v * outer v v = outer v v := by
    simp only [outer, Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]
  have hH : (reflAbout v)ᴴ = reflAbout v := by
    simp [reflAbout, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, outer_conj]
  rw [hH]
  simp only [reflAbout, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hO,
    Matrix.one_mul, Matrix.mul_one]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end QTimeLock.Eq3

open QTimeLock QTimeLock.Eq3 in
theorem solution :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∃ Q : ℕ, (Q : ℝ) ≤ C * Real.sqrt N ∧
      ∃ A : SearchAlg N Q, ∀ s : Fin N, A.succProb s = 1 := by
  refine ⟨2, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq1 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hN1
  set Q : ℕ := Nat.ceil (Real.sqrt N) with hQ
  have hQge : Real.sqrt N ≤ Q := Nat.le_ceil _
  have hQlt : (Q : ℝ) < Real.sqrt N + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  refine ⟨Q, by linarith, ?_⟩
  set θ : ℝ := Real.pi / (4 * Q + 2) with hθ
  have hD : (0 : ℝ) < 4 * Q + 2 := by positivity
  have hθ0 : 0 < θ := div_pos Real.pi_pos hD
  have hθ1 : θ < Real.pi / 2 := by
    rw [hθ, div_lt_div_iff₀ hD (by norm_num)]
    nlinarith [Real.pi_pos]
  have hθs : θ * Real.sqrt N ≤ 1 := by
    rw [hθ, div_mul_eq_mul_div, div_le_one hD]
    nlinarith [Real.pi_le_four, Real.pi_pos, Real.sqrt_nonneg (N : ℝ)]
  have hNs : (N : ℝ) * Real.sin θ ^ 2 ≤ 1 := by
    have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos])
    have hsθ : Real.sin θ ≤ θ := Real.sin_le hθ0.le
    have h1 : Real.sin θ * Real.sqrt N ≤ 1 :=
      (mul_le_mul_of_nonneg_right hsθ (Real.sqrt_nonneg _)).trans hθs
    have h2 : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have h3 : 0 ≤ Real.sin θ * Real.sqrt N := mul_nonneg hs0 (Real.sqrt_nonneg _)
    rw [h2]; nlinarith
  have hangle : (2 * (Q : ℝ) + 1) * θ = Real.pi / 2 := by
    rw [hθ]; field_simp; ring
  set I := initState (Fin N) θ with hI
  have hII : star I ⬝ᵥ I = 1 := init_dot_init N θ hNs
  let j0 : Fin N := ⟨0, hN⟩
  let A : SearchAlg N Q :=
    { e := 1
      init := lift I
      U := fun _ => reflAbout I ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)
      M := fun j => Matrix.diagonal fun a =>
        if a.1 = some j ∨ (a.1 = none ∧ j = j0) then 1 else 0
      unit_init := by
        show braket (lift I) (lift I) = 1
        rw [← hII]
        simp [braket, dotProduct, Fintype.sum_prod_type, lift]
      unitary := fun _ => by
        show _ ∈ Matrix.unitaryGroup _ ℂ
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, reflAbout_unitary I hII]
        simp
      povm := by
        refine ⟨fun j => Matrix.PosSemidef.diagonal fun a => by split_ifs <;> simp, ?_⟩
        ext a b
        rw [Matrix.sum_apply]
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hab : a = b
        · simp only [hab, if_true]
          rcases hb : b.1 with _ | j
          · simp
          · simp
        · simp [hab] }
  refine ⟨A, fun s => ?_⟩
  have hfinal : A.final s = lift (ket (some s)) := by
    have h1 : A.final s = (fun v => (reflAbout I ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
        ((markRefl (some s) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ v))^[Q] (lift I) := by
      have h := foldl_const (fun v => (reflAbout I ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
        ((markRefl (some s) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ v)) (List.finRange Q) (lift I)
      rw [List.length_finRange] at h
      exact h
    have h2 : ∀ q : ℕ, (fun v => (reflAbout I ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
        ((markRefl (some s) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ v))^[q] (lift I) =
        lift ((reflAbout I * markRefl (some s)) ^ q *ᵥ I) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Function.iterate_succ_apply', ih, kron_lift, kron_lift, pow_succ',
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, h2, eq3 N s θ hθ0 hθ1 hNs Q, hangle]
    simp
  show (braket (A.final s) (A.M s *ᵥ A.final s)).re = 1
  rw [hfinal]
  simp [braket, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, lift, ket, Matrix.diagonal_apply,
    A]

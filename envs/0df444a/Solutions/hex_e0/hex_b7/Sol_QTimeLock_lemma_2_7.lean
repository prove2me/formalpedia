-- Prove2me | solution 1 for QTimeLock.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:14:13.650535+00:00
-- url     : https://prove2.me/submissions/7718557c-2394-4a93-a10f-96ae67c49267

import Mathlib
import Definitions.hex_0d.hex_c8.Def_QTimeLock_Grover

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace Sol
open QTimeLock

lemma outer_mulVec {κ : Type} [Fintype κ] (u v w : κ → ℂ) :
    outer u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [outer, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma refl_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (v w : κ → ℂ) :
    reflAbout v *ᵥ w = (2 * (star v ⬝ᵥ w)) • v - w := by
  unfold reflAbout
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

lemma mark_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    markRefl s *ᵥ w = w - (2 * (star (ket s) ⬝ᵥ w)) • ket s := by
  unfold markRefl
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

lemma ket_dot {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    star (ket s) ⬝ᵥ w = w s := by
  simp [ket, dotProduct]

lemma dot_ket {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    star w ⬝ᵥ ket s = star (w s) := by
  simp [ket, dotProduct]

lemma init_init (N : ℕ) (θ : ℝ) (hN : (N : ℝ) * Real.sin θ ^ 2 ≤ 1) :
    star (initState (Fin N) θ) ⬝ᵥ initState (Fin N) θ = 1 := by
  simp only [dotProduct, Fintype.sum_option, initState, Pi.star_apply, RCLike.star_def,
    Complex.conj_ofReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  push_cast
  ring

end Sol

open QTimeLock in
theorem Sol.eq3 (N : ℕ) (s : Fin N) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hN : (N : ℝ) * Real.sin θ ^ 2 ≤ 1) (q : ℕ) :
    (reflAbout (initState (Fin N) θ) * markRefl (some s)) ^ q *ᵥ initState (Fin N) θ =
      (Real.sin ((2 * q + 1) * θ) : ℂ) • ket (some s) +
        (Real.cos ((2 * q + 1) * θ) : ℂ) • badVec (Fin N) θ s := by
  have hc : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩).ne'
  have hcC : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hc
  set I := initState (Fin N) θ with hI
  set S : Option (Fin N) → ℂ := ket (some s) with hS
  have hII : star I ⬝ᵥ I = 1 := Sol.init_init N θ hN
  have hSI : star S ⬝ᵥ I = (Real.sin θ : ℂ) := by rw [hS, Sol.ket_dot]; rfl
  have hIS : star I ⬝ᵥ S = (Real.sin θ : ℂ) := by
    rw [hS, Sol.dot_ket]; show (starRingEnd ℂ) ((Real.sin θ : ℂ)) = _; exact Complex.conj_ofReal _
  have hSS : star S ⬝ᵥ S = 1 := by rw [hS, Sol.ket_dot]; simp [ket]
  have GI : (reflAbout I * markRefl (some s)) *ᵥ I =
      (1 - 4 * (Real.sin θ : ℂ) ^ 2) • I + (2 * (Real.sin θ : ℂ)) • S := by
    rw [← Matrix.mulVec_mulVec, Sol.mark_mulVec, ← hS, hSI, Sol.refl_mulVec, dotProduct_sub,
      dotProduct_smul, hII, hIS]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have GS : (reflAbout I * markRefl (some s)) *ᵥ S =
      (-2 * (Real.sin θ : ℂ)) • I + S := by
    rw [← Matrix.mulVec_mulVec, Sol.mark_mulVec, ← hS, hSS, Sol.refl_mulVec, dotProduct_sub,
      dotProduct_smul, hIS]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  induction q with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    unfold badVec
    ext z
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, ← hI, ← hS]
    field_simp
    ring
  | succ q ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    unfold badVec
    rw [← hI, ← hS, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, GI, GS]
    set α : ℝ := (2 * (q : ℝ) + 1) * θ with hα
    have hα' : (2 * ((q + 1 : ℕ) : ℝ) + 1) * θ = α + 2 * θ := by rw [hα]; push_cast; ring
    rw [hα']
    have hcos' : Real.cos (α + 2 * θ) =
        Real.cos α * (1 - 2 * Real.sin θ ^ 2) - 2 * Real.sin θ * Real.cos θ * Real.sin α := by
      rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * Real.cos α) * Real.sin_sq_add_cos_sq θ
    have hsin' : Real.sin (α + 2 * θ) =
        Real.sin α * (1 - 2 * Real.sin θ ^ 2) + 2 * Real.sin θ * Real.cos θ * Real.cos α := by
      rw [Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * Real.sin α) * Real.sin_sq_add_cos_sq θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hk : Real.cos θ * (Real.cos θ)⁻¹ = 1 := mul_inv_cancel₀ hc
    have E1 : -2 * Real.sin θ * Real.sin α +
        Real.cos α * (Real.cos θ)⁻¹ * (1 - 2 * Real.sin θ ^ 2) =
        Real.cos (α + 2 * θ) * (Real.cos θ)⁻¹ := by
      linear_combination (-(Real.cos θ)⁻¹) * hcos' + (2 * Real.sin θ * Real.sin α) * hk
    have E2 : Real.sin α + Real.cos α * (Real.cos θ)⁻¹ * Real.sin θ =
        Real.sin (α + 2 * θ) - Real.cos (α + 2 * θ) * (Real.cos θ)⁻¹ * Real.sin θ := by
      linear_combination (-1 : ℝ) * hsin' + ((Real.cos θ)⁻¹ * Real.sin θ) * hcos' +
        (2 * Real.sin θ * Real.cos θ * Real.cos α - 2 * Real.sin θ ^ 2 * Real.sin α) * hk +
        (-2 * (Real.cos θ)⁻¹ * Real.sin θ * Real.cos α) * hsc
    have E1c : -2 * (Real.sin θ : ℂ) * (Real.sin α : ℂ) +
        (Real.cos α : ℂ) * (Real.cos θ : ℂ)⁻¹ * (1 - 2 * (Real.sin θ : ℂ) ^ 2) =
        (Real.cos (α + 2 * θ) : ℂ) * (Real.cos θ : ℂ)⁻¹ := by exact_mod_cast E1
    have E2c : (Real.sin α : ℂ) + (Real.cos α : ℂ) * (Real.cos θ : ℂ)⁻¹ * (Real.sin θ : ℂ) =
        (Real.sin (α + 2 * θ) : ℂ) -
          (Real.cos (α + 2 * θ) : ℂ) * (Real.cos θ : ℂ)⁻¹ * (Real.sin θ : ℂ) := by
      exact_mod_cast E2
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (I z) * E1c + (S z) * E2c

namespace Sol
open QTimeLock
open scoped Kronecker

/-- lift a vector to the register with a trivial one-dimensional workspace. -/
def lift {κ : Type} (w : κ → ℂ) : κ × Fin 1 → ℂ := fun z => w z.1

lemma kron_lift {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (w : κ → ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ lift w = lift (A *ᵥ w) := by
  ext ⟨a, b⟩
  simp [Matrix.mulVec, dotProduct, lift, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Subsingleton.elim b 0]

lemma outer_sq {κ : Type} [Fintype κ] (v : κ → ℂ) (hv : star v ⬝ᵥ v = 1) :
    outer v v * outer v v = outer v v := by
  unfold outer
  rw [Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]

lemma outer_herm {κ : Type} [Fintype κ] (v : κ → ℂ) : (outer v v)ᴴ = outer v v := by
  ext i j
  simp [outer, Matrix.vecMulVec_apply, mul_comm]

lemma refl_unitary {κ : Type} [Fintype κ] [DecidableEq κ] (v : κ → ℂ) (hv : star v ⬝ᵥ v = 1) :
    IsUnitary (reflAbout v ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have hH : (reflAbout v)ᴴ = reflAbout v := by
    unfold reflAbout
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, outer_herm, Matrix.conjTranspose_one]
    simp
  have hsq : reflAbout v * reflAbout v = 1 := by
    unfold reflAbout
    have hP := outer_sq v hv
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP, mul_one, one_mul]
    module
  unfold IsUnitary
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    hH, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hsq, one_mul,
    Matrix.one_kronecker_one]

/-- diagonal entries of the measurement effect for outcome `s`. -/
noncomputable def dd (N : ℕ) (s : Fin N) (z : Option (Fin N) × Fin 1) : ℝ :=
  if z.1 = some s then 1 else if z.1 = none then (N : ℝ)⁻¹ else 0

lemma dd_nonneg (N : ℕ) (s : Fin N) (z : Option (Fin N) × Fin 1) : 0 ≤ dd N s z := by
  unfold dd; split_ifs <;> positivity

lemma dd_sum (N : ℕ) (hN : 1 ≤ N) (z : Option (Fin N) × Fin 1) : ∑ s, dd N s z = 1 := by
  obtain ⟨a, b⟩ := z
  cases a with
  | none =>
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp [dd, hN0]
  | some x =>
    simp [dd]

lemma foldl_lift {N Q : ℕ} (I : Option (Fin N) → ℂ) (s : Fin N) (l : List (Fin Q)) :
    ∀ w : Option (Fin N) → ℂ,
      l.foldl (fun v _ => (reflAbout I ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
        ((markRefl (some s) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ v)) (lift w) =
      lift ((reflAbout I * markRefl (some s)) ^ l.length *ᵥ w) := by
  induction l with
  | nil => intro w; simp
  | cons t l ih =>
    intro w
    rw [List.foldl_cons, kron_lift, kron_lift, Matrix.mulVec_mulVec, ih, List.length_cons,
      pow_succ, Matrix.mulVec_mulVec]

end Sol

open QTimeLock in
open scoped Kronecker in
theorem solution :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∃ Q : ℕ, (Q : ℝ) ≤ C * Real.sqrt N ∧
      ∃ A : SearchAlg N Q, ∀ s : Fin N, A.succProb s = 1 := by
  refine ⟨2, ?_⟩
  intro N hN
  have hsN : (1 : ℝ) ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  set Q : ℕ := ⌈Real.pi * Real.sqrt N / 4⌉₊ with hQ
  have hQlo : Real.pi * Real.sqrt N / 4 ≤ Q := Nat.le_ceil _
  have hQhi : (Q : ℝ) < Real.pi * Real.sqrt N / 4 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hpi4 := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  refine ⟨Q, by nlinarith, ?_⟩
  have hQpos : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQlo
  set θ : ℝ := Real.pi / (4 * (Q : ℝ) + 2) with hθ
  have hden : (0 : ℝ) < 4 * (Q : ℝ) + 2 := by linarith
  have hθ0 : 0 < θ := div_pos hpi0 hden
  have hθ1 : θ < Real.pi / 2 := by
    rw [hθ, div_lt_div_iff₀ hden (by norm_num)]
    nlinarith
  have hθN : Real.sqrt N * θ ≤ 1 := by
    rw [hθ, ← mul_div_assoc, div_le_one hden]
    nlinarith
  have hNsin : (N : ℝ) * Real.sin θ ^ 2 ≤ 1 := by
    have h1 : Real.sin θ ≤ θ := Real.sin_le hθ0.le
    have h0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith)
    have h2 : Real.sqrt N * Real.sin θ ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans hθN
    have h3 : (Real.sqrt N * Real.sin θ) ^ 2 ≤ 1 :=
      pow_le_one₀ (mul_nonneg (Real.sqrt_nonneg _) h0) h2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at h3
  have hang : (2 * (Q : ℝ) + 1) * θ = Real.pi / 2 := by
    rw [hθ]; field_simp; ring
  have hII := Sol.init_init N θ hNsin
  have hunit : IsUnitVec (Sol.lift (initState (Fin N) θ)) := by
    unfold IsUnitVec braket
    rw [← hII]
    simp [dotProduct, Sol.lift, Fintype.sum_prod_type]
  have hpovm : IsPOVM (fun s : Fin N =>
      Matrix.diagonal fun z : Option (Fin N) × Fin 1 => ((Sol.dd N s z : ℝ) : ℂ)) := by
    refine ⟨?_, ?_⟩
    · intro s
      rw [Matrix.posSemidef_diagonal_iff]
      intro z
      exact Complex.zero_le_real.2 (Sol.dd_nonneg N s z)
    · ext i j
      rw [Matrix.sum_apply]
      by_cases h : i = j
      · subst h
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [← Complex.ofReal_sum, Sol.dd_sum N hN]; simp
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  let A : SearchAlg N Q :=
    { e := 1
      init := Sol.lift (initState (Fin N) θ)
      U := fun _ => reflAbout (initState (Fin N) θ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)
      M := fun s => Matrix.diagonal fun z => ((Sol.dd N s z : ℝ) : ℂ)
      unit_init := hunit
      unitary := fun _ => Sol.refl_unitary _ hII
      povm := hpovm }
  refine ⟨A, fun s => ?_⟩
  have hfin : A.final s = Sol.lift (ket (some s)) := by
    show (List.finRange Q).foldl (fun v _ =>
        (reflAbout (initState (Fin N) θ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
        ((markRefl (some s) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ v))
        (Sol.lift (initState (Fin N) θ)) = _
    rw [Sol.foldl_lift, List.length_finRange, Sol.eq3 N s θ hθ0 hθ1 hNsin Q, hang]
    simp
  unfold SearchAlg.succProb
  rw [hfin]
  show (braket (Sol.lift (ket (some s)))
    ((Matrix.diagonal fun z => ((Sol.dd N s z : ℝ) : ℂ)) *ᵥ Sol.lift (ket (some s)))).re = 1
  simp [braket, dotProduct, Matrix.mulVec_diagonal, Sol.lift, ket, Fintype.sum_prod_type,
    Fintype.sum_option, Sol.dd]

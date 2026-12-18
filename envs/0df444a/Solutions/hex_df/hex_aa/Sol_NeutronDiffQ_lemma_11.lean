-- Prove2me | solution 1 for NeutronDiffQ.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:11:47.501689+00:00
-- url     : https://prove2.me/submissions/0528d43b-185e-4ba9-aa2e-7ebfc3b94e27

import Mathlib
import Definitions.hex_c2.hex_8e.Def_NeutronDiffQ_BlockEnc

open scoped Matrix Kronecker

open NeutronDiffQ

namespace L11

lemma star_unitary {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (h : A ∈ Matrix.unitaryGroup n ℂ) : star A ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_star]
  exact Matrix.mem_unitaryGroup_iff'.mp h

lemma submatrix_unitary {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M ∈ Matrix.unitaryGroup n ℂ) (e₁ e₂ : m ≃ n) :
    M.submatrix e₁ e₂ ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, hM, Matrix.submatrix_one_equiv]

lemma kron_unitary {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (hA : A ∈ Matrix.unitaryGroup m ℂ)
    (hB : B ∈ Matrix.unitaryGroup n ℂ) : A ⊗ₖ B ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, hA, hB,
    Matrix.one_kronecker_one]

variable {b q : ℕ}

/-- `(r, rslack, c, cslack, anc) ↦ ((r, rslack, c, anc), cslack)`. -/
def eP : Reg b q ≃ RegP b q × Fin 2 where
  toFun x := ((x.1, x.2.1, x.2.2.1, x.2.2.2.2), x.2.2.2.1)
  invFun y := (y.1.1, y.1.2.1, y.1.2.2.1, y.2, y.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(r, rslack, c, cslack, anc) ↦ ((c, cslack, r, anc), rslack)`. -/
def eQ : Reg b q ≃ RegQ b q × Fin 2 where
  toFun x := ((x.2.2.1, x.2.2.2.1, x.1, x.2.2.2.2), x.2.1)
  invFun y := (y.1.2.2.1, y.2, y.1.1, y.1.2.1, y.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The register swap `r ↔ c`. -/
def eS : Reg b q ≃ Reg b q where
  toFun y := (y.2.2.1, y.2.1, y.1, y.2.2.2.1, y.2.2.2.2)
  invFun y := (y.2.2.1, y.2.1, y.1, y.2.2.2.1, y.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The regrouping used by `toAncSys`. -/
def eA : (Fin (2 ^ b) × Fin 2 × Fin 2 × Fin (2 ^ q)) × Fin (2 ^ b) ≃ Reg b q where
  toFun x := (x.1.1, x.1.2.1, x.2, x.1.2.2.1, x.1.2.2.2)
  invFun y := ((y.1, y.2.1, y.2.2.2.1, y.2.2.2.2), y.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma liftP_eq (P : Matrix (RegP b q) (RegP b q) ℂ) :
    liftP P = (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix eP eP := by
  ext x y
  simp only [liftP, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, eP, Equiv.coe_fn_mk,
    Matrix.one_apply]
  split_ifs <;> simp

lemma liftQ_eq (Q : Matrix (RegQ b q) (RegQ b q) ℂ) :
    liftQ Q = (Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix eQ eQ := by
  ext x y
  simp only [liftQ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, eQ, Equiv.coe_fn_mk,
    Matrix.one_apply]
  split_ifs <;> simp

lemma swapRC_eq :
    swapRC b q = (1 : Matrix (Reg b q) (Reg b q) ℂ).submatrix eS (Equiv.refl _) := by
  ext x y
  simp only [swapRC, Matrix.submatrix_apply, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by rw [h1]; rfl) h2
  · exact absurd (by have h2' : eS x = y := h2; subst h2'; rfl) h1
  · rfl

lemma toAncSys_eq (U : Matrix (Reg b q) (Reg b q) ℂ) : toAncSys U = U.submatrix eA eA := rfl

/-- The entries of `swap_{r,c} Q† P`. -/
lemma U_entry (P : Matrix (RegP b q) (RegP b q) ℂ) (Q : Matrix (RegQ b q) (RegQ b q) ℂ)
    (x y : Reg b q) :
    (swapRC b q * (liftQ Q)ᴴ * liftP P) x y =
      ∑ w, star (liftQ Q w (eS x)) * liftP P w y := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rw [Finset.sum_eq_single (eS x)]
  · have h1 : swapRC b q x (eS x) = 1 := by
      simp [swapRC, eS]
    rw [h1, one_mul, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
  · intro z _ hz
    have h0 : swapRC b q x z = 0 := by
      simp only [swapRC]
      rw [if_neg]
      intro h
      apply hz
      rw [h]; rfl
    rw [h0, zero_mul]
  · simp

/-- The block `⟨0|U|0⟩` as a sum over the registers `r, c, anc`. -/
lemma block_entry (P : Matrix (RegP b q) (RegP b q) ℂ) (Q : Matrix (RegQ b q) (RegQ b q) ℂ)
    (j k : Fin (2 ^ b)) :
    toAncSys (swapRC b q * (liftQ Q)ᴴ * liftP P) ((0, 0, 0, 0), j) ((0, 0, 0, 0), k) =
      ∑ r : Fin (2 ^ b), ∑ c : Fin (2 ^ b), ∑ an : Fin (2 ^ q),
        star (Q (c, 0, r, an) (0, 0, j, 0)) * P (r, 0, c, an) (0, 0, k, 0) := by
  rw [toAncSys_eq, Matrix.submatrix_apply, U_entry]
  simp only [eA, eS, Equiv.coe_fn_mk, liftQ, liftP, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp

end L11

open L11 in
/-- **Lemma 11** (arXiv:2604.05098v2, p. 23; restating [44, Lemma 47]). Let `A ∈ ℂ^{N_r × N_c}` be
nonzero with `max(N_r, N_c) ≤ m = 2^b`, and `A'` its `m × m` top-left embedding. Let `P` (the
column oracle, on registers `r, rslack, c, anc`) and `Q` (the row oracle, on `c, cslack, r, anc`)
be unitaries acting on the listed inputs as in (95)-(98), with `|1⟩_anc` any fixed ancilla basis
state `a₁ ≠ 0`. Then `swap_{r,c} Q† P` is a `(√(r_max c_max), q + b + 2, 0)`-block encoding of
`A'`, the ancillas being `r, rslack, cslack, anc` (in `|0⟩`) and the system register `c`. -/
theorem solution {Nr Nc b q : ℕ} (A : Matrix (Fin Nr) (Fin Nc) ℂ) (hA : A ≠ 0)
    (hNr : Nr ≤ 2 ^ b) (hNc : Nc ≤ 2 ^ b) (a₁ : Fin (2 ^ q)) (ha₁ : a₁ ≠ 0)
    (P : Matrix (RegP b q) (RegP b q) ℂ) (hP : P ∈ Matrix.unitaryGroup (RegP b q) ℂ)
    (Q : Matrix (RegQ b q) (RegQ b q) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (RegQ b q) ℂ)
    -- (95): `P|0⟩_r|0⟩_rslack|k⟩_c|0⟩_anc` for `k < N_c`
    (hP95 : ∀ k : Fin Nc,
      P *ᵥ Pi.single (0, 0, Fin.castLE hNc k, 0) 1 =
        (∑ j : Fin Nr, (Complex.exp (Complex.I * Complex.arg (A j k)) *
            (Real.sqrt (‖A j k‖ / cmax A) : ℂ)) • Pi.single (Fin.castLE hNr j, 0, Fin.castLE hNc k, 0) 1) +
          (Real.sqrt (1 - colSum A k / cmax A) : ℂ) • Pi.single (0, 1, Fin.castLE hNc k, 0) 1)
    -- (96): otherwise
    (hP96 : ∀ k : Fin (2 ^ b), Nc ≤ (k : ℕ) →
      P *ᵥ Pi.single (0, 0, k, 0) 1 = Pi.single (0, 0, k, a₁) 1)
    -- (97): `Q|0⟩_c|0⟩_cslack|j⟩_r|0⟩_anc` for `j < N_r`
    (hQ97 : ∀ j : Fin Nr,
      Q *ᵥ Pi.single (0, 0, Fin.castLE hNr j, 0) 1 =
        (∑ k : Fin Nc, (Real.sqrt (‖A j k‖ / rmax A) : ℂ) •
            Pi.single (Fin.castLE hNc k, 0, Fin.castLE hNr j, 0) 1) +
          (Real.sqrt (1 - rowSum A j / rmax A) : ℂ) • Pi.single (0, 1, Fin.castLE hNr j, 0) 1)
    -- (98): otherwise
    (hQ98 : ∀ j : Fin (2 ^ b), Nr ≤ (j : ℕ) →
      Q *ᵥ Pi.single (0, 0, j, 0) 1 = Pi.single (0, 0, j, a₁) 1) :
    IsBlockEncoding (toAncSys (swapRC b q * (liftQ Q)ᴴ * liftP P)) (0, 0, 0, 0)
      (Real.sqrt (rmax A * cmax A)) 0 (embedTL (2 ^ b) A) := by
  classical
  -- unitarity
  have hU : swapRC b q * (liftQ Q)ᴴ * liftP P ∈ Matrix.unitaryGroup (Reg b q) ℂ := by
    rw [swapRC_eq, liftQ_eq, liftP_eq]
    refine mul_mem (mul_mem ?_ ?_) ?_
    · exact submatrix_unitary _ (one_mem _) _ _
    · rw [← Matrix.star_eq_conjTranspose]
      exact star_unitary _ (submatrix_unitary _ (kron_unitary _ _ hQ (one_mem _)) _ _)
    · exact submatrix_unitary _ (kron_unitary _ _ hP (one_mem _)) _ _
  -- entries of the oracles
  have colP : ∀ (y v : RegP b q), P v y = (P *ᵥ Pi.single y 1) v := by
    intro y v; rw [Matrix.mulVec_single_one]; rfl
  have colQ : ∀ (y v : RegQ b q), Q v y = (Q *ᵥ Pi.single y 1) v := by
    intro y v; rw [Matrix.mulVec_single_one]; rfl
  -- `A ≠ 0` gives a nonzero entry, hence `r_max, c_max > 0`
  obtain ⟨j1, k1, hA1⟩ : ∃ j k, A j k ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext h)
  have hNr1 : 1 ≤ Nr := by have := j1.isLt; omega
  have hrmax : 0 < rmax A := by
    have h1 : ‖A j1 k1‖ ≤ rowSum A j1 :=
      Finset.single_le_sum (f := fun k => ‖A j1 k‖) (fun k _ => norm_nonneg _)
        (Finset.mem_univ k1)
    have h2 : rowSum A j1 ≤ rmax A := le_ciSup (Set.finite_range _).bddAbove j1
    have h3 : 0 < ‖A j1 k1‖ := norm_pos_iff.mpr hA1
    linarith
  have hcmax : 0 < cmax A := by
    have h1 : ‖A j1 k1‖ ≤ colSum A k1 :=
      Finset.single_le_sum (f := fun j => ‖A j k1‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ j1)
    have h2 : colSum A k1 ≤ cmax A := le_ciSup (Set.finite_range _).bddAbove k1
    have h3 : 0 < ‖A j1 k1‖ := norm_pos_iff.mpr hA1
    linarith
  refine ⟨?_, ?_⟩
  · rw [toAncSys_eq]; exact submatrix_unitary _ hU _ _
  · have hblock : embedTL (2 ^ b) A - ((Real.sqrt (rmax A * cmax A) : ℝ) : ℂ) •
        Matrix.of (fun j k => toAncSys (swapRC b q * (liftQ Q)ᴴ * liftP P)
          ((0, 0, 0, 0), j) ((0, 0, 0, 0), k)) = 0 := by
      ext j k
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply,
        smul_eq_mul]
      rw [block_entry]
      by_cases hj : (j : ℕ) < Nr
      · set j0 : Fin Nr := ⟨j, hj⟩ with hj0
        have hjj : Fin.castLE hNr j0 = j := Fin.ext rfl
        -- the `Q` column of `j`
        have hQj : ∀ v : RegQ b q, Q v (0, 0, j, 0) =
            ∑ k' : Fin Nc, (Real.sqrt (‖A j0 k'‖ / rmax A) : ℂ) *
                (if v = (Fin.castLE hNc k', 0, j, 0) then 1 else 0) +
              (Real.sqrt (1 - rowSum A j0 / rmax A) : ℂ) *
                (if v = (0, 1, j, 0) then 1 else 0) := by
          intro v
          rw [colQ, ← hjj, hQ97 j0]
          simp [Pi.single_apply]
        by_cases hk : (k : ℕ) < Nc
        · set k0 : Fin Nc := ⟨k, hk⟩ with hk0
          have hkk : Fin.castLE hNc k0 = k := Fin.ext rfl
          have hPk : ∀ v : RegP b q, P v (0, 0, k, 0) =
              ∑ j' : Fin Nr, (Complex.exp (Complex.I * Complex.arg (A j' k0)) *
                  (Real.sqrt (‖A j' k0‖ / cmax A) : ℂ)) *
                  (if v = (Fin.castLE hNr j', 0, k, 0) then 1 else 0) +
                (Real.sqrt (1 - colSum A k0 / cmax A) : ℂ) *
                  (if v = (0, 1, k, 0) then 1 else 0) := by
            intro v
            rw [colP, ← hkk, hP95 k0]
            simp [Pi.single_apply]
          have hemb : embedTL (2 ^ b) A j k = A j0 k0 := by
            simp [embedTL, hj, hk, hj0, hk0]
          rw [hemb]
          -- collapse the sum to `r = j`, `c = k`, `anc = 0`
          rw [Finset.sum_eq_single j, Finset.sum_eq_single k, Finset.sum_eq_single 0]
          · rw [hQj, hPk]
            rw [Finset.sum_eq_single k0, Finset.sum_eq_single j0]
            · simp only [hjj, hkk, if_true, mul_one]
              have hne : (0 : Fin 2) ≠ 1 := by decide
              simp only [Prod.mk.injEq, hne, false_and, and_false, if_false, mul_zero, add_zero]
              -- `√(rc) · √(|a|/r) e^{iθ} √(|a|/c) = a`
              have hr := hrmax
              have hc := hcmax
              set x := ‖A j0 k0‖ with hx
              have hx0 : 0 ≤ x := norm_nonneg _
              have hsq : Real.sqrt (rmax A * cmax A) * (Real.sqrt (x / rmax A) *
                  Real.sqrt (x / cmax A)) = x := by
                rw [← Real.sqrt_mul (div_nonneg hx0 hr.le), ← Real.sqrt_mul (by positivity)]
                rw [show rmax A * cmax A * (x / rmax A * (x / cmax A)) = x ^ 2 by
                  field_simp]
                exact Real.sqrt_sq hx0
              have key : ((Real.sqrt (rmax A * cmax A) : ℝ) : ℂ) *
                  (star ((Real.sqrt (x / rmax A) : ℝ) : ℂ) *
                    (Complex.exp (Complex.I * Complex.arg (A j0 k0)) *
                      ((Real.sqrt (x / cmax A) : ℝ) : ℂ))) =
                  ((Real.sqrt (rmax A * cmax A) * (Real.sqrt (x / rmax A) *
                    Real.sqrt (x / cmax A)) : ℝ) : ℂ) *
                    Complex.exp (Complex.arg (A j0 k0) * Complex.I) := by
                rw [Complex.star_def, Complex.conj_ofReal, mul_comm Complex.I]
                push_cast
                ring
              rw [key, hsq, hx, Complex.norm_mul_exp_arg_mul_I, sub_self]
            · intro j' _ hj'
              have : (Fin.castLE hNr j0, (0 : Fin 2), k, (0 : Fin (2 ^ q))) ≠
                  (Fin.castLE hNr j', 0, k, 0) := by
                intro h
                apply hj'
                have := congrArg Prod.fst h
                exact (Fin.castLE_injective hNr this).symm
              rw [hjj] at this
              simp [this]
            · simp
            · intro k' _ hk'
              have : (k, (0 : Fin 2), j, (0 : Fin (2 ^ q))) ≠ (Fin.castLE hNc k', 0, j, 0) := by
                intro h
                apply hk'
                have := congrArg Prod.fst h
                rw [← hkk] at this
                exact (Fin.castLE_injective hNc this).symm
              simp [this]
            · simp
          · -- `anc ≠ 0`
            intro an _ han
            rw [hPk]
            have hne : (0 : Fin 2) ≠ 1 := by decide
            simp [Prod.mk.injEq, han, hne]
          · simp
          · -- `c ≠ k`
            intro c _ hc
            apply Finset.sum_eq_zero
            intro an _
            rw [hPk]
            have hne : (0 : Fin 2) ≠ 1 := by decide
            simp [Prod.mk.injEq, hc, hne]
          · simp
          · -- `r ≠ j`
            intro r _ hr
            apply Finset.sum_eq_zero
            intro c _
            apply Finset.sum_eq_zero
            intro an _
            rw [hQj]
            have hne : (1 : Fin 2) ≠ 0 := by decide
            simp [Prod.mk.injEq, hr, hne]
          · simp
        · -- `k ≥ N_c`: the `P` column has ancilla `a₁ ≠ 0`
          have hPk : ∀ v : RegP b q, P v (0, 0, k, 0) = if v = (0, 0, k, a₁) then 1 else 0 := by
            intro v
            rw [colP, hP96 k (by omega)]
            simp [Pi.single_apply]
          have hemb : embedTL (2 ^ b) A j k = 0 := by simp [embedTL, hk]
          rw [hemb]
          have : ∑ r : Fin (2 ^ b), ∑ c : Fin (2 ^ b), ∑ an : Fin (2 ^ q),
              star (Q (c, 0, r, an) (0, 0, j, 0)) * P (r, 0, c, an) (0, 0, k, 0) = 0 := by
            apply Finset.sum_eq_zero; intro r _
            apply Finset.sum_eq_zero; intro c _
            apply Finset.sum_eq_zero; intro an _
            by_cases han : an = a₁
            · rw [hQj]
              have hne : (1 : Fin 2) ≠ 0 := by decide
              have han0 : an ≠ 0 := by rw [han]; exact ha₁
              simp [Prod.mk.injEq, han0, hne]
            · rw [hPk]
              simp [Prod.mk.injEq, han]
          rw [this, mul_zero, sub_self]
      · -- `j ≥ N_r`: the `Q` column has ancilla `a₁ ≠ 0`
        have hQj : ∀ v : RegQ b q, Q v (0, 0, j, 0) = if v = (0, 0, j, a₁) then 1 else 0 := by
          intro v
          rw [colQ, hQ98 j (by omega)]
          simp [Pi.single_apply]
        have hemb : embedTL (2 ^ b) A j k = 0 := by simp [embedTL, hj]
        rw [hemb]
        have hj0 : j ≠ 0 := by
          intro h; rw [h] at hj; simp at hj; omega
        have : ∑ r : Fin (2 ^ b), ∑ c : Fin (2 ^ b), ∑ an : Fin (2 ^ q),
            star (Q (c, 0, r, an) (0, 0, j, 0)) * P (r, 0, c, an) (0, 0, k, 0) = 0 := by
          apply Finset.sum_eq_zero; intro r _
          apply Finset.sum_eq_zero; intro c _
          apply Finset.sum_eq_zero; intro an _
          by_cases hcond : c = 0 ∧ r = j ∧ an = a₁
          · obtain ⟨rfl, rfl, rfl⟩ := hcond
            by_cases hk : (k : ℕ) < Nc
            · set k0 : Fin Nc := ⟨k, hk⟩ with hk0
              have hkk : Fin.castLE hNc k0 = k := Fin.ext rfl
              rw [colP (0, 0, k, 0), ← hkk, hP95 k0]
              have hne : (0 : Fin 2) ≠ 1 := by decide
              simp [Pi.single_apply, Prod.mk.injEq, ha₁, hne]
            · rw [colP (0, 0, k, 0), hP96 k (by omega)]
              simp [Pi.single_apply, Prod.mk.injEq, hj0]
          · rw [hQj]
            have : ¬ ((c, (0 : Fin 2), r, an) = (0, 0, j, a₁)) := by
              intro h
              simp only [Prod.mk.injEq] at h
              exact hcond ⟨h.1, h.2.2.1, h.2.2.2⟩
            simp [this]
        rw [this, mul_zero, sub_self]
    rw [hblock]
    simp [specNormC]

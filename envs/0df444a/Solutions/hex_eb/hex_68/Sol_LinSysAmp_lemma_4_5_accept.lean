-- Prove2me | solution 1 for LinSysAmp.lemma_4_5_accept
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:42:57.228906+00:00
-- url     : https://prove2.me/submissions/c6d1210f-5491-4fb4-b026-60773f5fbff7

import Mathlib
import Definitions.hex_8a.hex_bd.Def_LinSysAmp_rankUpdate

set_option autoImplicit false

open Matrix

namespace LSA

/-- numeric bound: ∏_{i<m} (q^m - q^i) ≥ (9/32) q^{m*m} -/
theorem gl_ratio (q : ℕ) (hq : 2 ≤ q) (m : ℕ) :
    (9 / 32 : ℝ) * (q : ℝ) ^ (m * m) ≤ ∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  -- recurrence
  have hrec : ∀ m : ℕ, ∏ i : Fin (m + 1), ((q : ℝ) ^ (m + 1) - (q : ℝ) ^ (i : ℕ)) =
      ((q : ℝ) ^ (m + 1) - 1) * (q : ℝ) ^ m * ∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ)) := by
    intro m
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have : ∏ i : Fin m, ((q : ℝ) ^ (m + 1) - (q : ℝ) ^ ((i : ℕ) + 1)) =
        ∏ i : Fin m, ((q : ℝ) * ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ))) := by
      apply Finset.prod_congr rfl; intro i _; ring
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  -- strengthened claim
  have key : ∀ m : ℕ, 2 ≤ m → ((9 / 32 : ℝ) + (3 / 8) * (1 / 2) ^ m) * (q : ℝ) ^ (m * m) ≤
      ∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · interval_cases m
        · omega
        · -- m+1 = 2
          rw [hrec, hrec, show (0 + 1 : ℕ) = 1 from rfl]
          simp only [Finset.univ_eq_empty, Finset.prod_empty]
          norm_num
          have h1 : (3 / 4 : ℝ) * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 - 1 := by nlinarith
          have h2 : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by linarith
          have h3 : (3 / 4 : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) / 2) ≤ ((q : ℝ) ^ 2 - 1) * ((q : ℝ) - 1) :=
            mul_le_mul h1 h2 (by positivity) (by nlinarith)
          nlinarith
      · have ih' := ih hm2
        rw [hrec]
        have hqm : (2 : ℝ) ^ (m + 1) ≤ (q : ℝ) ^ (m + 1) := pow_le_pow_left₀ (by norm_num) hq' _
        have hpos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq0 _
        have h2m : (1 / 2 : ℝ) ^ m ≤ 1 / 4 := by
          calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2
            _ = 1 / 4 := by norm_num
        have h2m0 : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        -- target: (9/32 + 3/8 (1/2)^(m+1)) q^((m+1)(m+1)) ≤ (q^(m+1) - 1) q^m P
        have hsq : (q : ℝ) ^ ((m + 1) * (m + 1)) = (q : ℝ) ^ (m + 1) * (q : ℝ) ^ m * (q : ℝ) ^ (m * m) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [hsq]
        set P := ∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ))
        set Q := (q : ℝ) ^ (m + 1)
        set R := (q : ℝ) ^ (m * m)
        have hR : 0 < R := pow_pos hq0 _
        have hQ : 2 * (2 : ℝ) ^ m ≤ Q := by rw [pow_succ] at hqm; linarith
        have h2pow : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
        -- (Q - 1) * P ≥ (Q-1) * c_m R and (Q-1) c_m ≥ c_{m+1} Q
        have hQ1 : 0 ≤ Q - 1 := by
          have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
          linarith
        have step1 : (Q - 1) * ((9 / 32 + 3 / 8 * (1 / 2) ^ m) * R) ≤ (Q - 1) * P :=
          mul_le_mul_of_nonneg_left ih' hQ1
        have step2 : (9 / 32 + 3 / 8 * (1 / 2) ^ (m + 1)) * Q ≤
            (Q - 1) * (9 / 32 + 3 / 8 * (1 / 2) ^ m) := by
          rw [pow_succ]
          -- with x = (1/2)^m, Q ≥ 2/x
          set x := (1 / 2 : ℝ) ^ m
          have hQx : 2 ≤ Q * x := by nlinarith
          nlinarith
        calc (9 / 32 + 3 / 8 * (1 / 2) ^ (m + 1)) * (Q * (q : ℝ) ^ m * R)
            = ((9 / 32 + 3 / 8 * (1 / 2) ^ (m + 1)) * Q) * ((q : ℝ) ^ m * R) := by ring
          _ ≤ ((Q - 1) * (9 / 32 + 3 / 8 * (1 / 2) ^ m)) * ((q : ℝ) ^ m * R) :=
            mul_le_mul_of_nonneg_right step2 (by positivity)
          _ = (q : ℝ) ^ m * ((Q - 1) * ((9 / 32 + 3 / 8 * (1 / 2) ^ m) * R)) := by ring
          _ ≤ (q : ℝ) ^ m * ((Q - 1) * P) := mul_le_mul_of_nonneg_left step1 hpos.le
          _ = (Q - 1) * (q : ℝ) ^ m * P := by ring
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · norm_num
    · simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, Fin.val_zero,
        pow_zero, pow_one, mul_one]
      linarith
  · have := key m hm
    have : (0 : ℝ) ≤ (3 / 8) * (1 / 2) ^ m * (q : ℝ) ^ (m * m) := by positivity
    nlinarith


section count
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- number of `U` with `1 + A U` invertible -/
noncomputable def good {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) : ℕ :=
  Fintype.card {U : Matrix ι ι F // (1 + A * U).det ≠ 0}

theorem good_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A P Q : Matrix ι ι F)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) : good (P * A * Q) = good A := by
  unfold good
  apply Fintype.card_congr
  refine
    { toFun := fun U => ⟨Q * U.1 * P, ?_⟩
      invFun := fun U => ⟨Q⁻¹ * U.1 * P⁻¹, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := U.2
    have e : (1 + P * A * Q * U.1).det = (1 + A * (Q * U.1 * P)).det := by
      rw [show P * A * Q * U.1 = P * (A * Q * U.1) by simp only [Matrix.mul_assoc],
        det_one_add_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [← e]; exact h
  · have h := U.2
    have e : (1 + P * A * Q * (Q⁻¹ * U.1 * P⁻¹)).det = (1 + A * U.1).det := by
      rw [show P * A * Q * (Q⁻¹ * U.1 * P⁻¹) = P * (A * U.1 * P⁻¹) by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hQ],
        det_one_add_mul_comm]
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
    rw [e]; exact h
  · intro U
    apply Subtype.ext
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one,
      Matrix.nonsing_inv_mul_cancel_left _ _ hQ]
  · intro U
    apply Subtype.ext
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_left _ _ hQ]

theorem good_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι F) : good (reindex e e A) = good A := by
  unfold good
  apply Fintype.card_congr
  have key : ∀ U : Matrix ι ι F,
      (1 + reindex e e A * reindex e e U) = reindex e e (1 + A * U) := by
    intro U
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv]
    ext i j
    simp [Matrix.one_apply]
  refine
    { toFun := fun U => ⟨reindex e.symm e.symm U.1, ?_⟩
      invFun := fun U => ⟨reindex e e U.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := U.2
    have := key (reindex e.symm e.symm U.1)
    rw [show reindex e e (reindex e.symm e.symm U.1) = U.1 by simp] at this
    rw [this, det_reindex_self] at h
    exact h
  · have h := U.2
    rw [key, det_reindex_self]; exact h
  · intro U; apply Subtype.ext; simp
  · intro U; apply Subtype.ext; simp


theorem card_det_ne_zero (m : ℕ) :
    Fintype.card {Y : Matrix (Fin m) (Fin m) F // Y.det ≠ 0} =
      ∏ i : Fin m, (Fintype.card F ^ m - Fintype.card F ^ (i : ℕ)) := by
  rw [← Matrix.card_GL_field, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact
    { toFun := fun Y => (Matrix.isUnit_iff_isUnit_det Y.1).mpr (isUnit_iff_ne_zero.mpr Y.2) |>.unit
      invFun := fun u => ⟨u.1, by
        have := (Matrix.isUnit_iff_isUnit_det u.1).mp u.isUnit
        exact isUnit_iff_ne_zero.mp this⟩
      left_inv := fun Y => Subtype.ext rfl
      right_inv := fun u => Units.ext rfl }

theorem card_one_add {S : Type*} [Fintype S] [DecidableEq S] :
    Fintype.card {X : Matrix S S F // (1 + X).det ≠ 0} =
      ∏ i : Fin (Fintype.card S), (Fintype.card F ^ Fintype.card S - Fintype.card F ^ (i : ℕ)) := by
  rw [← card_det_ne_zero]
  apply Fintype.card_congr
  let e := Fintype.equivFin S
  exact
    { toFun := fun X => ⟨reindex e e (1 + X.1), by rw [det_reindex_self]; exact X.2⟩
      invFun := fun Y => ⟨reindex e.symm e.symm Y.1 - 1, by
        rw [add_sub_cancel, det_reindex_self]; exact Y.2⟩
      left_inv := fun X => by apply Subtype.ext; simp
      right_inv := fun Y => by apply Subtype.ext; simp }

theorem good_block {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] :
    good (fromBlocks (1 : Matrix S S F) 0 0 (0 : Matrix T T F)) =
      Fintype.card {X : Matrix S S F // (1 + X).det ≠ 0} *
        Fintype.card (Matrix S T F × Matrix T S F × Matrix T T F) := by
  unfold good
  rw [← Fintype.card_prod]
  apply Fintype.card_congr
  have key : ∀ U : Matrix (S ⊕ T) (S ⊕ T) F,
      (1 + fromBlocks (1 : Matrix S S F) 0 0 (0 : Matrix T T F) * U).det =
        (1 + U.toBlocks₁₁).det := by
    intro U
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks U]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
    rw [det_fromBlocks_zero₂₁, det_one, mul_one]
  exact
    { toFun := fun U => (⟨U.1.toBlocks₁₁, by rw [← key]; exact U.2⟩,
        U.1.toBlocks₁₂, U.1.toBlocks₂₁, U.1.toBlocks₂₂)
      invFun := fun p => ⟨fromBlocks p.1.1 p.2.1 p.2.2.1 p.2.2.2, by
        rw [key, toBlocks_fromBlocks₁₁]; exact p.1.2⟩
      left_inv := fun U => by apply Subtype.ext; simp [Matrix.fromBlocks_toBlocks]
      right_inv := fun p => by simp }


theorem card_matrix {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    Fintype.card (Matrix X Y F) = Fintype.card F ^ (Fintype.card X * Fintype.card Y) := by
  have : Fintype.card (Matrix X Y F) = Fintype.card (X → Y → F) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_fun, Fintype.card_fun, ← pow_mul, mul_comm]

theorem good_block_ge {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] :
    (9 / 32 : ℝ) * (Fintype.card F : ℝ) ^ ((Fintype.card S + Fintype.card T) *
      (Fintype.card S + Fintype.card T)) ≤
      (good (fromBlocks (1 : Matrix S S F) 0 0 (0 : Matrix T T F)) : ℝ) := by
  rw [good_block, card_one_add]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h := gl_ratio (Fintype.card F) hq (Fintype.card S)
  have hcast : ((∏ i : Fin (Fintype.card S), (Fintype.card F ^ Fintype.card S -
      Fintype.card F ^ (i : ℕ)) : ℕ) : ℝ) =
      ∏ i : Fin (Fintype.card S), ((Fintype.card F : ℝ) ^ Fintype.card S -
        (Fintype.card F : ℝ) ^ (i : ℕ)) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) i.2.le)]
    push_cast; rfl
  have hc2 : (Fintype.card (Matrix S T F × Matrix T S F × Matrix T T F) : ℝ) =
      (Fintype.card F : ℝ) ^ (Fintype.card S * Fintype.card T + Fintype.card T * Fintype.card S +
        Fintype.card T * Fintype.card T) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_matrix (X := S) (Y := T),
      card_matrix (X := T) (Y := S), card_matrix (X := T) (Y := T)]
    push_cast
    rw [pow_add, pow_add]; ring
  rw [Nat.cast_mul, hcast, hc2]
  have hpos : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (Fintype.card S * Fintype.card T +
      Fintype.card T * Fintype.card S + Fintype.card T * Fintype.card T) := by positivity
  calc (9 / 32 : ℝ) * (Fintype.card F : ℝ) ^ ((Fintype.card S + Fintype.card T) *
        (Fintype.card S + Fintype.card T))
      = (9 / 32 * (Fintype.card F : ℝ) ^ (Fintype.card S * Fintype.card S)) *
        (Fintype.card F : ℝ) ^ (Fintype.card S * Fintype.card T + Fintype.card T * Fintype.card S +
          Fintype.card T * Fintype.card T) := by
        rw [mul_assoc, ← pow_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hpos

theorem good_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → F) :
    (9 / 32 : ℝ) * (Fintype.card F : ℝ) ^ (Fintype.card ι * Fintype.card ι) ≤
      (good (diagonal d) : ℝ) := by
  classical
  let d' : ι → F := fun i => if d i = 0 then 1 else d i
  let e : ι → F := fun i => if d i = 0 then 0 else 1
  have hde : diagonal d = diagonal d' * diagonal e * 1 := by
    rw [Matrix.mul_one, diagonal_mul_diagonal]
    congr 1; funext i
    simp only [d', e]
    by_cases h : d i = 0 <;> simp [h]
  have hu : IsUnit (diagonal d').det := by
    rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    simp only [d']
    by_cases h : d i = 0 <;> simp [h]
  rw [hde, good_mul _ _ _ hu (by simp)]
  let p : ι → Prop := fun i => d i ≠ 0
  have hblock : reindex (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm (diagonal e) =
      fromBlocks (1 : Matrix {i // p i} {i // p i} F) 0 0 (0 : Matrix {i // ¬ p i} {i // ¬ p i} F) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have hi : d i.1 ≠ 0 := i.2
      by_cases hij : i = j
      · subst hij; simp [e, hi]
      · have : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [e, hij, this, Matrix.one_apply]
    · have : i.1 ≠ j.1 := fun h => j.2 (h ▸ i.2)
      simp [this]
    · have : i.1 ≠ j.1 := fun h => i.2 (h ▸ j.2)
      simp [this]
    · have hi : d i.1 = 0 := not_not.mp i.2
      by_cases hij : i = j
      · subst hij; simp [e, hi]
      · have : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [this]
  rw [← good_reindex (Equiv.sumCompl p).symm, hblock]
  have hcard : Fintype.card ι = Fintype.card {i // p i} + Fintype.card {i // ¬ p i} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl p).symm
  rw [hcard]
  exact good_block_ge

theorem good_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) :
    (9 / 32 : ℝ) * (Fintype.card F : ℝ) ^ (Fintype.card ι * Fintype.card ι) ≤ (good A : ℝ) := by
  obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  rw [h, good_mul _ _ _ (by rw [Matrix.TransvectionStruct.det_toMatrix_prod]; simp)
    (by rw [Matrix.TransvectionStruct.det_toMatrix_prod]; simp)]
  exact good_diag D


theorem pad_count {n k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin n) (V : Matrix (Fin n) (Fin k) F) :
    (9 / 32 : ℝ) * (Fintype.card F : ℝ) ^ (n * k) ≤
      (Fintype.card {U : Matrix (Fin n) (Fin k) F // (1 + Vᵀ * U).det ≠ 0} : ℝ) := by
  classical
  let A : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) F :=
    Matrix.of fun i j => Sum.elim (fun i0 => V (e j) i0) (fun _ => 0) i
  have hn : n = k + m := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  -- det identity
  have hdet : ∀ U' : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) F,
      (1 + A * U').det = (1 + Vᵀ * (Matrix.of fun l c => U' (e.symm l) (Sum.inl c))).det := by
    intro U'
    have h11 : (1 + A * U').toBlocks₁₁ = 1 + Vᵀ * (Matrix.of fun l c => U' (e.symm l) (Sum.inl c)) := by
      ext i c
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, A, Sum.elim_inl]
      congr 1
      · simp [Matrix.one_apply]
      · exact Fintype.sum_equiv e _ _ (fun j => by simp)
    have h21 : (1 + A * U').toBlocks₂₁ = 0 := by
      ext i c
      simp [Matrix.toBlocks₂₁, Matrix.mul_apply, A, Matrix.one_apply]
    have h22 : (1 + A * U').toBlocks₂₂ = 1 := by
      ext i c
      simp [Matrix.toBlocks₂₂, Matrix.mul_apply, A, Matrix.one_apply]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (1 + A * U'), h21, h22]
    rw [det_fromBlocks_zero₂₁, h11, det_one, mul_one]
  have hcount : good A = Fintype.card {U : Matrix (Fin n) (Fin k) F // (1 + Vᵀ * U).det ≠ 0} *
      Fintype.card (Matrix (Fin k ⊕ Fin m) (Fin m) F) := by
    unfold good
    rw [← Fintype.card_prod]
    apply Fintype.card_congr
    exact
      { toFun := fun U' => (⟨Matrix.of fun l c => U'.1 (e.symm l) (Sum.inl c), by
            rw [← hdet]; exact U'.2⟩, Matrix.of fun i c => U'.1 i (Sum.inr c))
        invFun := fun p => ⟨Matrix.of fun i j => Sum.elim (fun c => p.1.1 (e i) c)
            (fun c => p.2 i c) j, by
            rw [hdet]
            have : (Matrix.of fun l c => (Matrix.of fun i j => Sum.elim (fun c => p.1.1 (e i) c)
                (fun c => p.2 i c) j : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) F) (e.symm l)
                (Sum.inl c) : Matrix (Fin n) (Fin k) F) = p.1.1 := by
              ext l c; simp
            rw [this]; exact p.1.2⟩
        left_inv := fun U' => by
          apply Subtype.ext; ext i j; rcases j with j | j <;> simp
        right_inv := fun p => by
          rcases p with ⟨⟨U, hU⟩, U2⟩
          simp only [Prod.mk.injEq, Subtype.mk.injEq]
          constructor
          · ext l c; simp
          · ext i c; simp }
  have hge := good_ge (F := F) A
  rw [hcount, Nat.cast_mul, card_matrix] at hge
  simp only [Fintype.card_sum, Fintype.card_fin] at hge
  rw [show n * k = (k + m) * k by rw [hn]]
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ ((k + m) * m) := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  have hsplit : (Fintype.card F : ℝ) ^ ((k + m) * (k + m)) =
      (Fintype.card F : ℝ) ^ ((k + m) * k) * (Fintype.card F : ℝ) ^ ((k + m) * m) := by
    rw [← pow_add]; congr 1; ring
  rw [hsplit] at hge
  push_cast at hge
  nlinarith


theorem ek_eq (n k : ℕ) :
    LinSysAmp.ek n k F = ∑ U : Matrix (Fin n) (Fin k) F, ∑ V : Matrix (Fin n) (Fin k) F,
      ((Fintype.card (Matrix (Fin n) (Fin k) F) : ℝ)⁻¹ *
        ((Fintype.card (Matrix (Fin n) (Fin k) F) : ℝ)⁻¹ *
          (if (1 + Vᵀ * U).det = 0 then 1 else 0))) := by
  unfold LinSysAmp.ek LinSysAmp.updateDist
  rw [PMF.bind_apply, tsum_fintype (L := .unconditional _)]
  rw [ENNReal.toReal_sum (fun U _ => ?_)]
  · apply Finset.sum_congr rfl
    intro U _
    rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun V _ => ?_)]
    · rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro V _
      rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, PMF.pure_apply]
      congr 1
      by_cases h : (1 + Vᵀ * U).det = 0
      · simp [h]
      · simp [h]
    · apply ENNReal.mul_ne_top
      · simp
      · exact PMF.apply_ne_top _ _
  · apply ENNReal.mul_ne_top
    · simp
    · exact PMF.apply_ne_top _ _

end count

end LSA

open LinSysAmp in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    (1 : ℝ) / 4 < 1 - ek n k F := by
  classical
  set N : ℝ := (Fintype.card (Matrix (Fin n) (Fin k) F) : ℝ) with hN
  have hNval : N = (Fintype.card F : ℝ) ^ (n * k) := by
    rw [hN, LSA.card_matrix]; push_cast; simp [Fintype.card_fin]
  have hNpos : 0 < N := by
    rw [hNval]; have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  have hsum1 : ∑ U : Matrix (Fin n) (Fin k) F, ∑ V : Matrix (Fin n) (Fin k) F,
      (N⁻¹ * (N⁻¹ * (1 : ℝ))) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← hN]; field_simp
  have h1 : 1 - ek n k F = ∑ U : Matrix (Fin n) (Fin k) F, ∑ V : Matrix (Fin n) (Fin k) F,
      (N⁻¹ * (N⁻¹ * (if (1 + Vᵀ * U).det ≠ 0 then 1 else 0))) := by
    rw [LSA.ek_eq, ← hsum1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro U _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro V _
    by_cases h : (1 + Vᵀ * U).det = 0 <;> simp [h, hN]
  rw [h1, Finset.sum_comm]
  -- inner sums
  have hinner : ∀ V : Matrix (Fin n) (Fin k) F,
      (9 / 32 : ℝ) * N⁻¹ ≤ ∑ U : Matrix (Fin n) (Fin k) F,
        (N⁻¹ * (N⁻¹ * (if (1 + Vᵀ * U).det ≠ 0 then 1 else 0))) := by
    intro V
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hc : ∑ U : Matrix (Fin n) (Fin k) F, (if (1 + Vᵀ * U).det ≠ 0 then (1 : ℝ) else 0) =
        (Fintype.card {U : Matrix (Fin n) (Fin k) F // (1 + Vᵀ * U).det ≠ 0} : ℝ) := by
      rw [Finset.sum_boole, Fintype.card_subtype]
    rw [hc]
    have e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (by omega))
    have hp := LSA.pad_count e V
    rw [← hNval] at hp
    have hNi : 0 < N⁻¹ := inv_pos.mpr hNpos
    calc (9 / 32 : ℝ) * N⁻¹ = N⁻¹ * (N⁻¹ * (9 / 32 * N)) := by field_simp
      _ ≤ _ := by gcongr
  have := Finset.sum_le_sum (fun V (_ : V ∈ (Finset.univ : Finset (Matrix (Fin n) (Fin k) F))) =>
    hinner V)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN] at this
  have h932 : (9 / 32 : ℝ) = N * (9 / 32 * N⁻¹) := by field_simp
  linarith

-- Prove2me | solution 1 for BoundInfo.eq_J_6_J_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:33:25.049005+00:00
-- url     : https://prove2.me/submissions/00a66a86-cc3e-4719-962d-903413bc38b8

import Mathlib
import Definitions.hex_b9.hex_36.Def_BoundInfo_QuantumStates

set_option autoImplicit false

open Classical
open BoundInfo Matrix Kronecker

noncomputable def aR (x : Fin 2) (i : ZMod 3) : ℝ :=
  if x = 0 then (if i = 0 then 0 else if i = 1 then 1 / 2 else 1)
  else 1 - (if i = 0 then 0 else if i = 1 then 1 / 2 else 1)

noncomputable def bR (y : Fin 2) (i : ZMod 3) : ℝ :=
  if y = 0 then (if i = 0 then 1 else if i = 1 then 1 / 2 else 0)
  else 1 - (if i = 0 then 1 else if i = 1 then 1 / 2 else 0)

noncomputable def pR (α : ℝ) (v : (ZMod 3 × ZMod 3) × Fin 7) : ℝ :=
    if v.2 = 0 then Real.sqrt (2 / 7) * (if v.1.1 = v.1.2 then (Real.sqrt 3)⁻¹ else 0)
    else if v.1 = flagPair v.2 then
      (if (v.2 : ℕ) ≤ 3 then Real.sqrt (α / 21) else Real.sqrt ((5 - α) / 21))
    else 0

noncomputable def p2 (α : ℝ) (v : (ZMod 3 × ZMod 3) × Fin 7) : ℝ :=
    if v.2 = 0 then  (if v.1.1 = v.1.2 then 2 / 21 else 0)
    else if v.1 = flagPair v.2 then
      (if (v.2 : ℕ) ≤ 3 then α / 21 else (5 - α) / 21)
    else 0

lemma pR_sq (α : ℝ) (h0 : 0 ≤ α) (h5 : α ≤ 5) (v) : pR α v * pR α v = p2 α v := by
  unfold pR p2
  split_ifs
  · rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num), ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  · simp
  · exact Real.mul_self_sqrt (by positivity)
  · exact Real.mul_self_sqrt (div_nonneg (by linarith) (by norm_num))
  · simp

lemma adapted_eq (α : ℝ) (h0 : 0 ≤ α) (h5 : α ≤ 5) (x y : Fin 2) (z : Option (Fin 2)) :
    adaptedLaw α (x, y, z) =
      ∑ v : (ZMod 3 × ZMod 3) × Fin 7, aR x v.1.1 * bR y v.1.2 * adaptedProb α z v.2 * p2 α v := by
  have hp : ∀ v, purification α v = ((pR α v : ℝ) : ℂ) := by
    intro v
    unfold purification pR phiVec
    split_ifs <;> simp
  have ha : aliceEffect x = Matrix.diagonal (fun i => ((aR x i : ℝ) : ℂ)) := by
    unfold aliceEffect aR
    congr 1; funext i
    split_ifs <;> simp
  have hb : bobEffect y = Matrix.diagonal (fun i => ((bR y i : ℝ) : ℂ)) := by
    unfold bobEffect bR
    congr 1; funext i
    split_ifs <;> simp
  unfold adaptedLaw eveEffect
  simp only [ha, hb, Matrix.diagonal_kronecker_diagonal, dotProduct, Matrix.mulVec_diagonal,
    Pi.star_apply, hp, Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← pR_sq α h0 h5]
  simp
  ring

lemma q_nonneg (α : ℝ) (h₂ : 2 ≤ α) (h₄ : α ≤ 4) (z : Option (Fin 2)) (k : Fin 7) :
    0 ≤ adaptedProb α z k := by
  have a1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have a0 : 0 < α⁻¹ := inv_pos.mpr (by linarith)
  have b1 : (5 - α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have b0 : 0 < (5 - α)⁻¹ := inv_pos.mpr (by linarith)
  rcases z with _ | l
  · fin_cases k <;> simp [adaptedProb] <;> nlinarith
  · fin_cases l <;> fin_cases k <;> simp [adaptedProb] <;> nlinarith

/-- The unique flag on which the purification is supported, for a given two-qutrit index. -/
def fl (p : ZMod 3 × ZMod 3) : Fin 7 :=
  if p = (0, 1) then 1 else if p = (1, 2) then 2 else if p = (2, 0) then 3 else
  if p = (1, 0) then 4 else if p = (2, 1) then 5 else if p = (0, 2) then 6 else 0

lemma fl_spec : ∀ v : (ZMod 3 × ZMod 3) × Fin 7,
    (v.2 = 0 ∧ v.1.1 = v.1.2) ∨ (v.2 ≠ 0 ∧ v.1 = flagPair v.2) → v.2 = fl v.1 := by
  decide

lemma pR_supp (α : ℝ) (p : ZMod 3 × ZMod 3) (k : Fin 7) :
    pR α (p, k) = if k = fl p then pR α (p, fl p) else 0 := by
  by_cases h : k = fl p
  · rw [if_pos h, h]
  · rw [if_neg h]
    have := fl_spec (p, k)
    unfold pR
    by_cases h1 : k = 0
    · by_cases h2 : p.1 = p.2
      · exact absurd (this (Or.inl ⟨h1, h2⟩)) h
      · simp [h1, h2]
    · by_cases h2 : p = flagPair k
      · exact absurd (this (Or.inr ⟨h1, h2⟩)) h
      · simp [h1, h2]

section
variable (α : ℝ) (z : Option (Fin 2)) {r : ℕ} (nz : {k : Fin 7 // 0 < adaptedProb α z k} ≃ Fin r)

lemma omega_prim (hr : r ≠ 0) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / r)) r :=
  Complex.isPrimitiveRoot_exp r hr

lemma omega_conj (hr : r ≠ 0) :
    (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I / r)) =
      (Complex.exp (2 * Real.pi * Complex.I / r))⁻¹ := by
  rw [Complex.inv_eq_conj]
  exact Complex.norm_eq_one_of_pow_eq_one (omega_prim hr).pow_eq_one hr

lemma eta_pos (ℓ : ℕ) (k : Fin 7) (h : 0 < adaptedProb α z k) :
    refinementVec α z nz ℓ k = ((Real.sqrt (adaptedProb α z k / r) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I / r) ^ (ℓ * ((nz ⟨k, h⟩ : Fin r) : ℕ)) := by
  unfold refinementVec; rw [dif_pos h]

lemma eta_neg (ℓ : ℕ) (k : Fin 7) (h : ¬ 0 < adaptedProb α z k) :
    refinementVec α z nz ℓ k = 0 := by
  unfold refinementVec; rw [dif_neg h]

lemma eta_sq (hq : ∀ k, 0 ≤ adaptedProb α z k) (hr : r ≠ 0) (ℓ : ℕ) (k : Fin 7) :
    refinementVec α z nz ℓ k * (starRingEnd ℂ) (refinementVec α z nz ℓ k) =
      ((adaptedProb α z k / r : ℝ) : ℂ) := by
  by_cases h : 0 < adaptedProb α z k
  · rw [eta_pos α z nz ℓ k h, map_mul, map_pow, omega_conj hr, Complex.conj_ofReal, inv_pow]
    have hne : Complex.exp (2 * Real.pi * Complex.I / r) ^ (ℓ * ((nz ⟨k, h⟩ : Fin r) : ℕ)) ≠ 0 :=
      pow_ne_zero _ (Complex.exp_ne_zero _)
    have hs : Real.sqrt (adaptedProb α z k / r) * Real.sqrt (adaptedProb α z k / r) =
        adaptedProb α z k / r := Real.mul_self_sqrt (div_nonneg (hq k) (Nat.cast_nonneg r))
    set W := Complex.exp (2 * Real.pi * Complex.I / r) ^ (ℓ * ((nz ⟨k, h⟩ : Fin r) : ℕ)) with hW
    have e : ((Real.sqrt (adaptedProb α z k / r) : ℝ) : ℂ) * W *
        (((Real.sqrt (adaptedProb α z k / r) : ℝ) : ℂ) * W⁻¹) =
        ((Real.sqrt (adaptedProb α z k / r) : ℝ) : ℂ) * ((Real.sqrt (adaptedProb α z k / r) : ℝ) : ℂ) := by
      field_simp
    rw [e, ← Complex.ofReal_mul, hs]
  · rw [eta_neg α z nz ℓ k h]
    have : adaptedProb α z k = 0 := le_antisymm (not_lt.mp h) (hq k)
    simp [this]

lemma part1 (hq : ∀ k, 0 ≤ adaptedProb α z k) :
    (∑ ℓ : Fin r, vecMulVec (refinementVec α z nz ℓ) (star (refinementVec α z nz ℓ)) =
      eveEffect α z) := by
  ext k k'
  rw [Matrix.sum_apply]
  simp only [vecMulVec_apply, Pi.star_apply, eveEffect, Matrix.diagonal_apply, RCLike.star_def]
  by_cases h : 0 < adaptedProb α z k
  swap
  · have h0 : adaptedProb α z k = 0 := le_antisymm (not_lt.mp h) (hq k)
    simp [eta_neg α z nz _ k h, h0]
  by_cases h' : 0 < adaptedProb α z k'
  swap
  · have h0 : adaptedProb α z k' = 0 := le_antisymm (not_lt.mp h') (hq k')
    simp only [eta_neg α z nz _ k' h', map_zero, mul_zero, Finset.sum_const_zero]
    split_ifs with hk
    · rw [hk, h0]; simp
    · rfl
  have hr : r ≠ 0 := by
    rintro rfl
    exact (nz ⟨k, h⟩).elim0
  set ω := Complex.exp (2 * Real.pi * Complex.I / r) with hω
  have hprim : IsPrimitiveRoot ω r := omega_prim hr
  set a := ((nz ⟨k, h⟩ : Fin r) : ℕ) with ha
  set b := ((nz ⟨k', h'⟩ : Fin r) : ℕ) with hb
  have hterm : ∀ ℓ : Fin r, refinementVec α z nz ℓ k * (starRingEnd ℂ) (refinementVec α z nz ℓ k') =
      ((Real.sqrt (adaptedProb α z k / r) : ℝ) : ℂ) * ((Real.sqrt (adaptedProb α z k' / r) : ℝ) : ℂ) *
        (ω ^ a * (ω⁻¹) ^ b) ^ (ℓ : ℕ) := by
    intro ℓ
    rw [eta_pos α z nz ℓ k h, eta_pos α z nz ℓ k' h', map_mul, map_pow, omega_conj hr,
      Complex.conj_ofReal, mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b]
    ring
  rw [Finset.sum_congr rfl (fun ℓ _ => hterm ℓ), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun i => (ω ^ a * (ω⁻¹) ^ b) ^ i) r]
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  by_cases hk : k = k'
  · subst hk
    rw [if_pos rfl]
    have : ω ^ a * (ω⁻¹) ^ b = 1 := by
      rw [inv_pow]; exact mul_inv_cancel₀ (pow_ne_zero _ hω0)
    rw [this]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hs : Real.sqrt (adaptedProb α z k / r) * Real.sqrt (adaptedProb α z k / r) =
        adaptedProb α z k / r := Real.mul_self_sqrt (div_nonneg (hq k) (Nat.cast_nonneg r))
    rw [← Complex.ofReal_mul, hs]
    push_cast
    have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    field_simp
  · rw [if_neg hk]
    have hab : a ≠ b := by
      intro hab
      apply hk
      have := nz.injective (Fin.ext hab)
      exact congrArg Subtype.val this
    have hne : ω ^ a * (ω⁻¹) ^ b ≠ 1 := by
      intro h1
      apply hab
      apply hprim.pow_inj (Fin.is_lt _) (Fin.is_lt _)
      rw [inv_pow] at h1
      field_simp at h1
      exact h1
    have hpow : (ω ^ a * (ω⁻¹) ^ b) ^ r = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul, inv_pow,
        hprim.pow_eq_one]
      simp
    rw [geom_sum_eq hne, hpow]
    simp

end

theorem solution (α : ℝ) (h₂ : 2 ≤ α) (h₄ : α ≤ 4) (z : Option (Fin 2)) {r : ℕ}
    (nz : {k : Fin 7 // 0 < adaptedProb α z k} ≃ Fin r) :
    (∑ ℓ : Fin r, vecMulVec (refinementVec α z nz ℓ) (star (refinementVec α z nz ℓ)) =
      eveEffect α z) ∧
    ∀ (x y : Fin 2) (ℓ : Fin r),
      (star (purification α) ⬝ᵥ (((aliceEffect x ⊗ₖ bobEffect y) ⊗ₖ
          vecMulVec (refinementVec α z nz ℓ) (star (refinementVec α z nz ℓ))) *ᵥ
          purification α)).re =
        adaptedLaw α (x, y, z) / r := by
  have hq := q_nonneg α h₂ h₄ z
  refine ⟨part1 α z nz hq, ?_⟩
  intro x y ℓ
  have hr : r ≠ 0 := by
    rintro rfl
    exact ℓ.elim0
  rw [adapted_eq α (by linarith) (by linarith)]
  have hp : ∀ v, purification α v = ((pR α v : ℝ) : ℂ) := by
    intro v
    unfold purification pR phiVec
    split_ifs <;> simp
  have ha : aliceEffect x = Matrix.diagonal (fun i => ((aR x i : ℝ) : ℂ)) := by
    unfold aliceEffect aR
    congr 1; funext i
    split_ifs <;> simp
  have hb : bobEffect y = Matrix.diagonal (fun i => ((bR y i : ℝ) : ℂ)) := by
    unfold bobEffect bR
    congr 1; funext i
    split_ifs <;> simp
  set η := refinementVec α z nz ℓ with hη
  have key : ∀ p k, (((aliceEffect x ⊗ₖ bobEffect y) ⊗ₖ vecMulVec η (star η)) *ᵥ purification α) (p, k) =
      ((aR x p.1 * bR y p.2 : ℝ) : ℂ) * (η k * (starRingEnd ℂ) (η (fl p))) * ((pR α (p, fl p) : ℝ) : ℂ) := by
    intro p k
    rw [ha, hb, Matrix.diagonal_kronecker_diagonal]
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
      vecMulVec_apply, Pi.star_apply, RCLike.star_def, hp]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p (fun p' _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (fl p) (fun k' _ hne => by rw [pR_supp, if_neg hne]; simp)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hLHS : star (purification α) ⬝ᵥ (((aliceEffect x ⊗ₖ bobEffect y) ⊗ₖ vecMulVec η (star η)) *ᵥ
      purification α) = ((∑ p : ZMod 3 × ZMod 3, aR x p.1 * bR y p.2 *
        (adaptedProb α z (fl p) / r) * (pR α (p, fl p) * pR α (p, fl p)) : ℝ) : ℂ) := by
    simp only [dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [key, Pi.star_apply, RCLike.star_def, hp, Complex.conj_ofReal]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (fl p) (fun k' _ hne => by rw [pR_supp, if_neg hne]; simp)
      (fun h => absurd (Finset.mem_univ _) h)]
    have := eta_sq α z nz hq hr ℓ (fl p)
    rw [← hη] at this
    rw [this]
    push_cast
    ring
  rw [hLHS, Complex.ofReal_re]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (fl p) (fun k' _ hne => by
    rw [← pR_sq α (by linarith) (by linarith), pR_supp, if_neg hne]; simp)
      (fun h => absurd (Finset.mem_univ _) h)]
  rw [← pR_sq α (by linarith) (by linarith)]
  ring

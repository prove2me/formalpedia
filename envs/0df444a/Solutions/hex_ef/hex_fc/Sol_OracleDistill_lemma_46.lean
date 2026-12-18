-- Prove2me | solution 1 for OracleDistill.lemma_46
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:26:32.050497+00:00
-- url     : https://prove2.me/submissions/9d664bd2-325d-40d0-9c52-919d71bb7acd

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_91.hex_3e.Def_OracleDistill_QueryProblems

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L46

/-- A superoperator is determined by its action on matrix units. -/
lemma expand {α β : Type} [Fintype α] [DecidableEq α] (Φ : Superop α β) (M : Matrix α α ℂ)
    (i j : β) : ∑ a, ∑ b, M a b * Φ (single a b 1) i j = Φ M i j := by
  have h : Φ M = ∑ a, ∑ b, M a b • Φ (single a b 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- `⊗ᵢ Φᵢ` on a product operator. -/
lemma piMap_piMat {L : ℕ} {α β : Type} [Fintype α] [DecidableEq α]
    (Φs : Fin L → Superop α β) (Ms : Fin L → Matrix α α ℂ) (y₁ y₂ : Fin L → β) :
    piMap Φs (piMat Ms) y₁ y₂ = ∏ l, Φs l (Ms l) (y₁ l) (y₂ l) := by
  simp only [piMap, piMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  have h1 : ∀ x₁ : Fin L → α, ∑ x₂ : Fin L → α, ∏ l, (Ms l (x₁ l) (x₂ l) *
      Φs l (single (x₁ l) (x₂ l) 1) (y₁ l) (y₂ l)) =
      ∏ l, ∑ b, (Ms l (x₁ l) b * Φs l (single (x₁ l) b 1) (y₁ l) (y₂ l)) := by
    intro x₁
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [h1]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
    (f := fun l a => ∑ b, Ms l a b * Φs l (single a b 1) (y₁ l) (y₂ l))]
  apply Finset.prod_congr rfl
  intro l _
  exact expand (Φs l) (Ms l) (y₁ l) (y₂ l)

lemma conj_proj {α β : Type} [Fintype α] (V : Matrix β α ℂ) (v : α → ℂ) :
    conjChan V (proj v) = proj (V *ᵥ v) := by
  ext i j
  simp only [conjChan, LinearMap.coe_mk, AddHom.coe_mk, proj, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    star_sum, star_mul']
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

lemma trace_conj {α : Type} [Fintype α] [DecidableEq α] (P : Matrix α α ℂ) (hP : Pᴴ * P = 1)
    (X : Matrix α α ℂ) : (P * X * Pᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, hP, Matrix.one_mul]

lemma pX_u : pXᴴ * pX = 1 := by
  ext i j; cases i <;> cases j <;> simp [pX, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]

lemma pY_u : pYᴴ * pY = 1 := by
  ext i j; cases i <;> cases j <;> simp [pY, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]

lemma pZ_u : pZᴴ * pZ = 1 := by
  ext i j; cases i <;> cases j <;> simp [pZ, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]

lemma depol_apply (p : ℝ) (X : Matrix Bool Bool ℂ) :
    depol p X = ((1 - p : ℝ) : ℂ) • X + ((p / 3 : ℝ) : ℂ) •
      (pX * X * pXᴴ + pY * X * pYᴴ + pZ * X * pZᴴ) := by
  simp [depol, conjChan]

lemma depol_trace (p : ℝ) (X : Matrix Bool Bool ℂ) : (depol p X).trace = X.trace := by
  rw [depol_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_add, trace_conj _ pX_u, trace_conj _ pY_u, trace_conj _ pZ_u]
  simp only [smul_eq_mul]
  push_cast
  ring

lemma depol_one (p : ℝ) : depol p 1 = 1 := by
  rw [depol_apply]
  ext i j; cases i <;> cases j <;>
    simp [pX, pY, pZ, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] <;> ring

lemma depol_X (p : ℝ) : depol p pX = ((1 - 4 * p / 3 : ℝ) : ℂ) • pX := by
  rw [depol_apply]
  ext i j; cases i <;> cases j <;>
    simp [pX, pY, pZ, Matrix.mul_apply, Fintype.sum_bool] <;> ring

lemma single_piMat {n : ℕ} (c₁ c₂ : Bits n) :
    (single c₁ c₂ (1 : ℂ) : Matrix (Bits n) (Bits n) ℂ) =
      piMat (fun i => (single (c₁ i) (c₂ i) (1 : ℂ) : Matrix Bool Bool ℂ)) := by
  ext x y
  simp only [piMat, Matrix.of_apply, Matrix.single_apply]
  by_cases h : c₁ = x ∧ c₂ = y
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    symm
    rw [not_and_or] at h
    rcases h with h | h
    · obtain ⟨i, hi⟩ : ∃ i, c₁ i ≠ x i := by
        by_contra hc; push_neg at hc; exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · obtain ⟨i, hi⟩ : ∃ i, c₂ i ≠ y i := by
        by_contra hc; push_neg at hc; exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma trace_piMap_depol {n : ℕ} (p : ℝ) (c₁ c₂ : Bits n) :
    ∑ w : Bits n, (piMap (fun _ : Fin n => depol p) (single c₁ c₂ 1)) w w =
      if c₁ = c₂ then 1 else 0 := by
  rw [single_piMat]
  simp_rw [piMap_piMat]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
    (f := fun i b => (depol p (single (c₁ i) (c₂ i) 1)) b b)]
  have h : ∀ i : Fin n, ∑ b ∈ (Finset.univ : Finset Bool), (depol p (single (c₁ i) (c₂ i) 1)) b b =
      if c₁ i = c₂ i then 1 else 0 := by
    intro i
    have := depol_trace p (single (c₁ i) (c₂ i) 1)
    have h2 : (single (c₁ i) (c₂ i) (1 : ℂ) : Matrix Bool Bool ℂ).trace =
        if c₁ i = c₂ i then 1 else 0 := by
      split_ifs with h
      · rw [h, Matrix.trace_single_eq_same]
      · exact Matrix.trace_single_eq_of_ne _ _ _ h
    rw [h2] at this
    rw [← this]; rfl
  simp_rw [h]
  split_ifs with hc
  · subst hc; simp
  · obtain ⟨i, hi⟩ : ∃ i, c₁ i ≠ c₂ i := by
      by_contra h'; push_neg at h'; exact hc (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Tracing out a register acted on by `D_p^{⊗n}`. -/
lemma ptr_tensor {α β : Type} [Fintype α] [DecidableEq α] {n : ℕ} (Φ : Superop α β) (p : ℝ)
    (X : Matrix (α × Bits n) (α × Bits n) ℂ) (i j : β) :
    ∑ w : Bits n, (tensorMap Φ (piMap fun _ : Fin n => depol p) X) (i, w) (j, w) =
      Φ (Matrix.of fun a₁ a₂ => ∑ c, X (a₁, c) (a₂, c)) i j := by
  rw [← expand]
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a₂ _
  rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c₁ _
  rw [Finset.sum_comm]
  have : ∀ c₂ : Bits n, ∑ w : Bits n, X (a₁, c₁) (a₂, c₂) * Φ (single a₁ a₂ 1) i j *
      (piMap (fun _ : Fin n => depol p) (single c₁ c₂ 1)) w w =
      X (a₁, c₁) (a₂, c₂) * Φ (single a₁ a₂ 1) i j * (if c₁ = c₂ then 1 else 0) := by
    intro c₂; rw [← Finset.mul_sum, trace_piMap_depol]
  simp_rw [this]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

section simon

variable {n : ℕ}

lemma sgn_prod (a z : Bits n) :
    sgn a z = ∏ i, (if (a i && z i) = true then (-1 : ℂ) else 1) := by
  unfold sgn
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma sgn_mul (a b z : Bits n) : sgn a z * sgn b z = sgn (xorB a b) z := by
  rw [sgn_prod, sgn_prod, sgn_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases z i <;> simp

lemma sgn_comm (a z : Bits n) : sgn a z = sgn z a := by
  unfold sgn dotB; congr 2; ext i; simp [Bool.and_comm]

lemma star_sgn (a z : Bits n) : star (sgn a z) = sgn a z := by unfold sgn; simp

lemma sgn_sq (a z : Bits n) : sgn a z * sgn a z = 1 := by
  rw [sgn_mul]
  have : xorB a a = zeroB n := by funext i; unfold xorB zeroB; cases a i <;> rfl
  rw [this]; unfold sgn dotB zeroB; simp

lemma sgn_zero_right (a : Bits n) : sgn a (zeroB n) = 1 := by unfold sgn dotB zeroB; simp

lemma sgn_sum (d : Bits n) :
    ∑ c : Bits n, sgn d c = if d = zeroB n then (2 : ℂ) ^ n else 0 := by
  simp_rw [sgn_prod]
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => if (d i && b) = true then (-1 : ℂ) else 1)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  have e : ∀ i, ∑ b ∈ (Finset.univ : Finset Bool), (if (d i && b) = true then (-1 : ℂ) else 1) =
      if d i = true then 0 else 2 := by
    intro i; cases d i <;> simp <;> norm_num
  simp_rw [e]
  split_ifs with hd
  · subst hd; simp [zeroB]
  · obtain ⟨i, hi⟩ : ∃ i, d i = true := by
      by_contra hc; push_neg at hc; apply hd; funext i; simpa [zeroB] using hc i
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

lemma sqrt2_pow_sq : ((Real.sqrt 2 : ℂ) ^ n) * ((Real.sqrt 2 : ℂ) ^ n) = (2 : ℂ) ^ n := by
  rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

lemma sqrt2_ne : ((Real.sqrt 2 : ℂ) ^ n) ≠ 0 := by
  apply pow_ne_zero
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

/-- The state after the first Hadamard layer is uniform. -/
lemma u_val (z w : Bits n) :
    ((hadamardN n ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) *ᵥ
      (fun zw : Bits n × Bits n => ket (zeroB n) zw.1 * plusState n zw.2)) (z, w) =
      1 / (2 : ℂ) ^ n := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ket]
  rw [Finset.sum_eq_single (zeroB n)]
  · rw [Finset.sum_eq_single w]
    · simp only [if_true, mul_one]
      unfold hadamardN plusState
      rw [sgn_zero_right]
      rw [← sqrt2_pow_sq]
      field_simp [sqrt2_ne]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ w) h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The reduced state on the index register after the oracle. -/
lemma ptr_phi (s : Bits n) (hs : s ≠ zeroB n) (f : Bits n → Bits n) (hf : f ∈ simonSet n s)
    (v : Bits n × Bits n → ℂ) (hv : ∀ z w, v (z, w) = 1 / (2 : ℂ) ^ n) :
    (Matrix.of fun a₁ a₂ => ∑ c, proj (boolOracleU f *ᵥ v) (a₁, c) (a₂, c)) =
      (1 / (2 : ℂ) ^ n) • (piMat (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) +
        piMat (fun i => if s i then pX else 1)) := by
  ext a₁ a₂
  simp only [Matrix.of_apply, proj, boolOracleU, Matrix.mulVec_diagonal, hv, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  have e1 : ∀ c, sgn (f a₁) c * (1 / (2 : ℂ) ^ n) * star (sgn (f a₂) c * (1 / (2 : ℂ) ^ n)) =
      (1 / (2 : ℂ) ^ n) * (1 / (2 : ℂ) ^ n) * sgn (xorB (f a₁) (f a₂)) c := by
    intro c
    rw [star_mul', star_sgn, ← sgn_mul]
    simp only [star_div₀, star_one, star_pow]
    have : star (2 : ℂ) = 2 := by simp
    rw [this]; ring
  simp_rw [e1]
  rw [← Finset.mul_sum, sgn_sum]
  -- the piMat entries
  have hI : piMat (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) a₁ a₂ = if a₁ = a₂ then 1 else 0 := by
    simp only [piMat, Matrix.of_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; simp
    · obtain ⟨i, hi⟩ : ∃ i, a₁ i ≠ a₂ i := by
        by_contra hc; push_neg at hc; exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hX : piMat (fun i => if s i then pX else (1 : Matrix Bool Bool ℂ)) a₁ a₂ =
      if a₁ = xorB a₂ s then 1 else 0 := by
    simp only [piMat, Matrix.of_apply]
    have e : ∀ i, (if s i then pX else (1 : Matrix Bool Bool ℂ)) (a₁ i) (a₂ i) =
        if a₁ i = xor (a₂ i) (s i) then 1 else 0 := by
      intro i
      cases hsi : s i <;> cases a₁ i <;> cases a₂ i <;> simp [pX, Matrix.one_apply]
    simp_rw [e]
    split_ifs with h
    · apply Finset.prod_eq_one; intro i _
      have := congrFun h i
      unfold xorB at this
      rw [if_pos this]
    · obtain ⟨i, hi⟩ : ∃ i, a₁ i ≠ xor (a₂ i) (s i) := by
        by_contra hc; push_neg at hc; exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [hI, hX]
  have hpow : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases h1 : a₁ = a₂
  · subst h1
    have hx : xorB (f a₁) (f a₁) = zeroB n := by
      funext i; unfold xorB zeroB; cases f a₁ i <;> rfl
    have hne : a₁ ≠ xorB a₁ s := by
      intro h; apply hs; funext i
      have h' := congrFun h i
      unfold xorB at h'
      unfold zeroB
      revert h'
      cases a₁ i <;> cases s i <;> simp
    rw [hx, if_pos rfl, if_pos rfl, if_neg hne, add_zero, mul_one, mul_assoc,
      one_div_mul_cancel hpow, mul_one]
  · by_cases h2 : a₁ = xorB a₂ s
    · have hfe : f a₁ = f a₂ := by
        apply (hf a₁ a₂).mpr
        right; rw [h2]; funext i; unfold xorB; cases a₂ i <;> cases s i <;> rfl
      have hx : xorB (f a₁) (f a₂) = zeroB n := by
        rw [hfe]; funext i; unfold xorB zeroB; cases f a₂ i <;> rfl
      rw [hx, if_pos rfl, if_neg h1, if_pos h2, zero_add, mul_one, mul_assoc,
        one_div_mul_cancel hpow, mul_one]
    · have hfe : f a₁ ≠ f a₂ := by
        intro h
        rcases (hf a₁ a₂).mp h with h' | h'
        · apply h1; funext i
          have h'' := congrFun h' i
          unfold xorB zeroB at h''
          revert h''
          cases a₁ i <;> cases a₂ i <;> simp
        · apply h2; rw [← h']; funext i; unfold xorB; cases a₁ i <;> cases a₂ i <;> rfl
      have hx : xorB (f a₁) (f a₂) ≠ zeroB n := by
        intro h; apply hfe; funext i
        have h'' := congrFun h i
        unfold xorB zeroB at h''
        revert h''
        cases f a₁ i <;> cases f a₂ i <;> simp
      rw [if_neg hx, if_neg h1, if_neg h2]
      simp

end simon

section simon2

variable {n : ℕ}

lemma piMat_one_apply (a₁ a₂ : Bits n) :
    piMat (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) a₁ a₂ = if a₁ = a₂ then 1 else 0 := by
  simp only [piMat, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, a₁ i ≠ a₂ i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma piMat_X_apply (s a₁ a₂ : Bits n) :
    piMat (fun i => if s i then pX else (1 : Matrix Bool Bool ℂ)) a₁ a₂ =
      if a₁ = xorB a₂ s then 1 else 0 := by
  simp only [piMat, Matrix.of_apply]
  have e : ∀ i, (if s i then pX else (1 : Matrix Bool Bool ℂ)) (a₁ i) (a₂ i) =
      if a₁ i = xor (a₂ i) (s i) then 1 else 0 := by
    intro i
    cases hsi : s i <;> cases a₁ i <;> cases a₂ i <;> simp [pX, Matrix.one_apply]
  simp_rw [e]
  split_ifs with h
  · apply Finset.prod_eq_one; intro i _
    have := congrFun h i
    unfold xorB at this
    rw [if_pos this]
  · obtain ⟨i, hi⟩ : ∃ i, a₁ i ≠ xor (a₂ i) (s i) := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- `D_p^{⊗n}` on the reduced state `2^{-n}(I + X^s)`. -/
lemma depol_ptr (s : Bits n) (p : ℝ) (k l : Bits n) :
    piMap (fun _ : Fin n => depol p) ((1 / (2 : ℂ) ^ n) •
      (piMat (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) +
        piMat (fun i => if s i then pX else 1))) k l =
      (1 / (2 : ℂ) ^ n) * ((if k = l then 1 else 0) +
        ((1 - 4 * p / 3 : ℝ) : ℂ) ^ weight s * (if k = xorB l s then 1 else 0)) := by
  rw [map_smul, map_add, Matrix.smul_apply, Matrix.add_apply, piMap_piMat, piMap_piMat, smul_eq_mul]
  congr 1
  have h1 : ∀ i : Fin n, depol p (1 : Matrix Bool Bool ℂ) (k i) (l i) =
      (1 : Matrix Bool Bool ℂ) (k i) (l i) := by intro i; rw [depol_one]
  have h2 : ∀ i : Fin n, depol p (if s i then pX else 1) (k i) (l i) =
      (if s i then ((1 - 4 * p / 3 : ℝ) : ℂ) else 1) *
        (if s i then pX else (1 : Matrix Bool Bool ℂ)) (k i) (l i) := by
    intro i
    cases s i
    · simp [depol_one]
    · simp [depol_X]
  simp_rw [h1, h2]
  rw [Finset.prod_mul_distrib]
  have h3 := piMat_one_apply k l
  have h4 := piMat_X_apply s k l
  simp only [piMat, Matrix.of_apply] at h3 h4
  rw [h3, h4, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma had_apply (y k : Bits n) : hadamardN n y k = sgn y k / (Real.sqrt 2 : ℂ) ^ n := rfl

lemma star_had (y k : Bits n) : star (hadamardN n y k) = hadamardN n y k := by
  rw [had_apply, star_div₀, star_sgn]
  congr 1
  simp

/-- The final Hadamard layer and the measurement of the index register. -/
lemma had_sum (s y : Bits n) (c : ℂ) :
    ∑ k : Bits n, ∑ l : Bits n, hadamardN n y k * star (hadamardN n y l) *
      ((1 / (2 : ℂ) ^ n) * ((if k = l then 1 else 0) + c * (if k = xorB l s then 1 else 0))) =
      (1 / (2 : ℂ) ^ n) * (1 + c * sgn y s) := by
  have hpow : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hHH : ∀ k l : Bits n, hadamardN n y k * star (hadamardN n y l) =
      sgn y k * sgn y l / (2 : ℂ) ^ n := by
    intro k l
    rw [star_had, had_apply, had_apply, ← sqrt2_pow_sq]
    field_simp [sqrt2_ne]
  simp_rw [hHH, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => if k = xorB l s then
    sgn y k * sgn y l / 2 ^ n * (1 / 2 ^ n * c) else 0)]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e1 : ∀ k : Bits n, sgn y k * sgn y k / (2 : ℂ) ^ n * (1 / 2 ^ n) = 1 / 2 ^ n * (1 / 2 ^ n) := by
    intro k; rw [sgn_sq]
  have e2 : ∀ l : Bits n, sgn y (xorB l s) * sgn y l / (2 : ℂ) ^ n * (1 / 2 ^ n * c) =
      sgn y s * (1 / 2 ^ n * c) * (1 / 2 ^ n) := by
    intro l
    rw [sgn_comm y (xorB l s), ← sgn_mul, sgn_comm l y, sgn_comm s y]
    have : sgn y l * sgn y s * sgn y l = sgn y s := by
      rw [mul_comm (sgn y l) (sgn y s), mul_assoc, sgn_sq, mul_one]
    calc sgn y l * sgn y s * sgn y l / 2 ^ n * (1 / 2 ^ n * c)
        = (sgn y l * sgn y s * sgn y l) / 2 ^ n * (1 / 2 ^ n * c) := by ring
      _ = _ := by rw [this]; ring
  simp_rw [e1, e2]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ]
  have hcard : (Fintype.card (Bits n) : ℂ) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; ring
  simp only [nsmul_eq_mul, hcard]
  field_simp

end simon2

lemma round_entry {n : ℕ} (σ : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ) (y w : Bits n) :
    conjChan (hadamardN n ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) σ (y, w) (y, w) =
      ∑ k, ∑ l, hadamardN n y k * σ (k, w) (l, w) * star (hadamardN n y l) := by
  have h1 : ∀ b, ((hadamardN n ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * σ) (y, w) b =
      ∑ a, hadamardN n y a * σ (a, w) b := by
    intro b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp [ite_mul, mul_ite, Finset.sum_ite_eq]
  simp only [conjChan, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [h1]
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have h2 : ∀ b₁ : Bits n, ∑ b₂ : Bits n, (∑ a, hadamardN n y a * σ (a, w) (b₁, b₂)) *
      star (hadamardN n y b₁ * (if w = b₂ then 1 else 0)) =
      (∑ a, hadamardN n y a * σ (a, w) (b₁, w)) * star (hadamardN n y b₁) := by
    intro b₁
    rw [Finset.sum_eq_single w]
    · rw [if_pos rfl, mul_one]
    · intro x _ hx; rw [if_neg (Ne.symm hx), mul_zero, star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ w) h
  simp_rw [h2, Finset.sum_mul]
  rw [Finset.sum_comm]

end L46

/-- **Lemma 46** (Noisy Simon sampling reproduces the LSN problem; arXiv:2609.31596v1, Lemma 46,
p. 95). Simon's algorithm, run with the i.i.d.-depolarizing Simon oracle `Õ_f = D_p^{⊗2n} ∘ O_f` for
an `f` satisfying the promise of Simon's problem with hidden string `s`, samples bitstrings
distributed exactly as in the LSN problem with parameters `n` and
`τ = (1/2)(1 − (1 − 4p/3)^{|s|})`: `Pr[y] = (2/N)(1 − τ)` if `y·s = 0 mod 2`, `(2/N)τ` if
`y·s = 1 mod 2` (G10), and bitstrings measured in different rounds are independent.
Formalized: for every number `k` of rounds (each a fresh `|0^n⟩|+⟩^{⊗n}`, `H^{⊗n}`, one query,
`H^{⊗n}`, measurement of the index register), the joint law of the outcomes is the product of the
LSN law; phase-oracle convention; `s ≠ 0`, `p ∈ [0, 1]`. -/
theorem solution (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Bits n) (hs : s ≠ zeroB n)
    (f : Bits n → Bits n) (hf : f ∈ simonSet n s) (k : ℕ) (ys : Fin k → Bits n) :
    simonJointProb (iidDepolOracle p f) k ys =
      ∏ i, lsnProb s ((1 - (1 - 4 * p / 3) ^ weight s) / 2) (ys i) := by
  set c : ℝ := (1 - 4 * p / 3) ^ weight s with hc
  set ψ0 : Bits n × Bits n → ℂ := fun zw => ket (zeroB n) zw.1 * plusState n zw.2 with hψ0
  set φ := boolOracleU f *ᵥ ((hadamardN n ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) *ᵥ ψ0) with hφ
  -- one round
  have hround : ∀ y : Bits n, ∑ w : Bits n,
      simonRound (iidDepolOracle p f) (simonInit n) (y, w) (y, w) =
        (((2 / 2 ^ n * (if dotB y s % 2 = 0 then 1 - (1 - c) / 2 else (1 - c) / 2)) : ℝ) : ℂ) := by
    intro y
    have e1 : simonRound (iidDepolOracle p f) (simonInit n) =
        conjChan (hadamardN n ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ))
          (iidOn (depol p) n n (proj φ)) := by
      simp only [simonRound, iidDepolOracle, boolOracle, simonInit, LinearMap.comp_apply]
      rw [L46.conj_proj, L46.conj_proj]
    rw [e1]
    simp_rw [L46.round_entry]
    rw [Finset.sum_comm]
    have e2 : ∀ k : Bits n, ∑ w : Bits n, ∑ l : Bits n,
        hadamardN n y k * (iidOn (depol p) n n (proj φ)) (k, w) (l, w) * star (hadamardN n y l) =
        ∑ l : Bits n, hadamardN n y k * star (hadamardN n y l) *
          ∑ w : Bits n, (iidOn (depol p) n n (proj φ)) (k, w) (l, w) := by
      intro k
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _
      ring
    simp_rw [e2]
    have e3 : ∀ k l : Bits n, ∑ w : Bits n, (iidOn (depol p) n n (proj φ)) (k, w) (l, w) =
        (1 / (2 : ℂ) ^ n) * ((if k = l then 1 else 0) +
          ((1 - 4 * p / 3 : ℝ) : ℂ) ^ weight s * (if k = xorB l s then 1 else 0)) := by
      intro k l
      unfold iidOn
      rw [L46.ptr_tensor, L46.ptr_phi s hs f hf
        ((hadamardN n ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) *ᵥ ψ0) (fun z w => L46.u_val z w),
        L46.depol_ptr]
    simp_rw [e3]
    rw [L46.had_sum]
    -- compare with the LSN law
    have hsg : sgn y s = if dotB y s % 2 = 0 then 1 else -1 := by
      unfold sgn
      split_ifs with h
      · exact Even.neg_one_pow (Nat.even_iff.mpr h)
      · exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    rw [hsg]
    have hcc : ((1 - 4 * p / 3 : ℝ) : ℂ) ^ weight s = ((c : ℝ) : ℂ) := by rw [hc]; push_cast; ring
    rw [hcc]
    split_ifs with h
    · push_cast; field_simp; ring
    · push_cast; field_simp; ring
  -- the rounds factorize
  unfold simonJointProb
  have hfac : ∀ ws : Fin k → Bits n,
      piMap (fun _ : Fin k => simonRound (iidDepolOracle p f)) (piMat fun _ : Fin k => simonInit n)
        (fun i => (ys i, ws i)) (fun i => (ys i, ws i)) =
      ∏ i, simonRound (iidDepolOracle p f) (simonInit n) (ys i, ws i) (ys i, ws i) := by
    intro ws
    exact L46.piMap_piMat _ _ _ _
  simp_rw [hfac]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
    (f := fun i w => simonRound (iidDepolOracle p f) (simonInit n) (ys i, w) (ys i, w))]
  simp_rw [hround]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  apply Finset.prod_congr rfl
  intro i _
  unfold lsnProb
  rw [hc]


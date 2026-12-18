-- Prove2me | solution 1 for ConstDepthUnitary.all_unitaries_constant_depth
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:42:02.207139+00:00
-- url     : https://prove2.me/submissions/b0151eb7-6092-4e75-b06a-0fe792b2bf41
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit
import Definitions.hex_b4.hex_13.Def_ConstDepthUnitary_CleanlyImplements
import Definitions.hex_f3.hex_5b.Def_ConstDepthUnitary_zeroBlock
import Definitions.hex_f5.hex_f5.Def_ConstDepthUnitary_ImplementsWithin
import Definitions.hex_7c.hex_60.Def_ConstDepthUnitary_Lg
import Theorems.hex_37.hex_fa.Thm_ConstDepthUnitary_all_unitaries_shallow
import Theorems.hex_2d.hex_96.Thm_ConstDepthUnitary_exact_boost
import Theorems.hex_6c.hex_3c.Thm_ConstDepthUnitary_qacf_to_standard

set_option autoImplicit false

open ConstDepthUnitary
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace CDU

open Matrix

section Embed

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- `I ⊗ |0⟩` is an isometry. -/
lemma ancEmbed_isometry : (ancEmbed S A)ᴴ * ancEmbed S A = 1 := by
  ext x x'
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (Sum.elim x (fun _ => false))]
  · simp only [Matrix.conjTranspose_apply, ancEmbed, Matrix.of_apply, Matrix.one_apply]
    by_cases h : x = x'
    · subst h; simp
    · simp [h]
  · intro y _ hy
    simp only [Matrix.conjTranspose_apply, ancEmbed, Matrix.of_apply]
    by_cases h : (fun s => y (Sum.inl s)) = x ∧ ∀ a, y (Sum.inr a) = false
    · exfalso
      apply hy
      funext v
      rcases v with s | a
      · simp [← h.1]
      · simp [h.2 a]
    · simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma norm_ancEmbed_conjTranspose_le : ‖(ancEmbed S A)ᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (ancEmbed S A)
  rw [ancEmbed_isometry] at h
  have h1 : ‖(1 : Matrix (S → Bool) (S → Bool) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp
  nlinarith [norm_nonneg (ancEmbed S A)]

lemma norm_sub_zeroBlock_le (C : Circuit (S ⊕ A)) (U : Matrix (S → Bool) (S → Bool) ℂ) :
    ‖U - zeroBlock C‖ ≤ ‖C.matrix * ancEmbed S A - ancEmbed S A * U‖ := by
  have e : U - zeroBlock C =
      (ancEmbed S A)ᴴ * (ancEmbed S A * U - C.matrix * ancEmbed S A) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ancEmbed_isometry, Matrix.one_mul, zeroBlock,
      Matrix.mul_assoc]
  rw [e]
  calc ‖(ancEmbed S A)ᴴ * (ancEmbed S A * U - C.matrix * ancEmbed S A)‖
      ≤ ‖(ancEmbed S A)ᴴ‖ * ‖ancEmbed S A * U - C.matrix * ancEmbed S A‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖ancEmbed S A * U - C.matrix * ancEmbed S A‖ :=
        mul_le_mul_of_nonneg_right norm_ancEmbed_conjTranspose_le (norm_nonneg _)
    _ = ‖C.matrix * ancEmbed S A - ancEmbed S A * U‖ := by rw [one_mul, norm_sub_rev]

/-- An exact zero-ancilla block of a unitary circuit is a clean implementation. -/
lemma clean_of_zeroBlock (C : Circuit (S ⊕ A)) (U : Matrix (S → Bool) (S → Bool) ℂ)
    (hC : C.matrix ∈ Matrix.unitaryGroup (S ⊕ A → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (S → Bool) ℂ) (h : zeroBlock C = U) :
    CleanlyImplements C U := by
  set E := ancEmbed S A
  set M := C.matrix
  have hM : Mᴴ * M = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hC
    rwa [Matrix.star_eq_conjTranspose] at this
  have hUU : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hE : Eᴴ * E = 1 := ancEmbed_isometry
  have hz : Eᴴ * M * E = U := h
  have hz' : Eᴴ * Mᴴ * E = Uᴴ := by
    rw [← hz]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have key : (M * E - E * U)ᴴ * (M * E - E * U) = 0 := by
    have e1 : Eᴴ * Mᴴ * (M * E) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul, hE]
    have e2 : Eᴴ * Mᴴ * (E * U) = Uᴴ * U := by rw [← Matrix.mul_assoc, hz']
    have e3 : Uᴴ * Eᴴ * (M * E) = Uᴴ * U := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hz]
    have e4 : Uᴴ * Eᴴ * (E * U) = Uᴴ * U := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, e2, e3, e4, hUU]
    abel
  have := Matrix.conjTranspose_mul_self_eq_zero.1 key
  exact sub_eq_zero.1 this

end Embed

/-! ### Circuit matrices are unitary -/

section Unitary

open scoped Kronecker

lemma submatrix_mem_unitary' {m p : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (e : p ≃ m) (A : Matrix m m ℂ) (hA : A ∈ Matrix.unitaryGroup m ℂ) :
    A.submatrix e e ∈ Matrix.unitaryGroup p ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, hA, Matrix.submatrix_one_equiv]

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Splitting the wires into `q` and the rest. -/
def split1 (q : W) : (W → Bool) ≃ Bool × ({v // v ≠ q} → Bool) where
  toFun x := (x q, fun v => x v.1)
  invFun r := fun v => if h : v = q then r.1 else r.2 ⟨v, h⟩
  left_inv x := by
    funext v
    by_cases h : v = q
    · subst h; simp
    · simp [h]
  right_inv r := by
    obtain ⟨a, r⟩ := r
    refine Prod.ext ?_ ?_
    · simp
    · funext v
      simp [v.2]

/-- Splitting the wires into `p`, `q` and the rest. -/
def split2 (p q : W) (hpq : p ≠ q) : (W → Bool) ≃ (Bool × Bool) × ({v // v ≠ p ∧ v ≠ q} → Bool) where
  toFun x := ((x p, x q), fun v => x v.1)
  invFun r := fun v => if h : v = p then r.1.1 else if h' : v = q then r.1.2 else r.2 ⟨v, h, h'⟩
  left_inv x := by
    funext v
    by_cases h : v = p
    · subst h; simp
    · by_cases h' : v = q
      · subst h'; simp [h]
      · simp [h, h']
  right_inv r := by
    obtain ⟨⟨a, b⟩, r⟩ := r
    have hqp : q ≠ p := Ne.symm hpq
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp [hqp]
    · funext v
      simp [v.2.1, v.2.2]

lemma gate_one_eq (q : W) (u : Matrix.unitaryGroup Bool ℂ) :
    (Gate.one q u).matrix =
      ((u : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix ({v // v ≠ q} → Bool) ({v // v ≠ q} → Bool) ℂ)).submatrix
        (split1 q) (split1 q) := by
  ext x y
  simp only [Gate.matrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    split1, Equiv.coe_fn_mk, Matrix.one_apply]
  by_cases h : ∀ v, v ≠ q → x v = y v
  · have h' : (fun v : {v // v ≠ q} => x v.1) = (fun v => y v.1) := funext fun v => h v.1 v.2
    rw [if_pos h, if_pos h', mul_one]
  · have h' : ¬ (fun v : {v // v ≠ q} => x v.1) = (fun v => y v.1) := by
      intro hc
      exact h fun v hv => congrFun hc ⟨v, hv⟩
    rw [if_neg h, if_neg h', mul_zero]

lemma gate_two_eq (p q : W) (hpq : p ≠ q) (u : Matrix.unitaryGroup (Bool × Bool) ℂ) :
    (Gate.two p q hpq u).matrix =
      ((u : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ
        (1 : Matrix ({v // v ≠ p ∧ v ≠ q} → Bool) ({v // v ≠ p ∧ v ≠ q} → Bool) ℂ)).submatrix
        (split2 p q hpq) (split2 p q hpq) := by
  ext x y
  simp only [Gate.matrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    split2, Equiv.coe_fn_mk, Matrix.one_apply]
  by_cases h : ∀ v, v ≠ p → v ≠ q → x v = y v
  · have h' : (fun v : {v // v ≠ p ∧ v ≠ q} => x v.1) = (fun v => y v.1) :=
      funext fun v => h v.1 v.2.1 v.2.2
    rw [if_pos h, if_pos h', mul_one]
  · have h' : ¬ (fun v : {v // v ≠ p ∧ v ≠ q} => x v.1) = (fun v => y v.1) := by
      intro hc
      exact h fun v hv hv' => congrFun hc ⟨v, hv, hv'⟩
    rw [if_neg h, if_neg h', mul_zero]

lemma fanoutMap_invol (c : W) (T : Finset W) (hc : c ∉ T) (y : W → Bool) :
    Gate.fanoutMap c T (Gate.fanoutMap c T y) = y := by
  funext v
  have hcc : Gate.fanoutMap c T y c = y c := by simp [Gate.fanoutMap, hc]
  by_cases hv : v ∈ T
  · have e1 : Gate.fanoutMap c T (Gate.fanoutMap c T y) v =
        xor (Gate.fanoutMap c T y v) (Gate.fanoutMap c T y c) := by
      simp [Gate.fanoutMap, hv]
    have e2 : Gate.fanoutMap c T y v = xor (y v) (y c) := by simp [Gate.fanoutMap, hv]
    rw [e1, e2, hcc]
    cases y v <;> cases y c <;> rfl
  · simp [Gate.fanoutMap, hv]

lemma gate_matrix_mem (g : Gate W) : g.matrix ∈ Matrix.unitaryGroup (W → Bool) ℂ := by
  cases g with
  | one q u =>
    rw [gate_one_eq]
    exact submatrix_mem_unitary' _ _ (Matrix.kronecker_mem_unitary u.2 (one_mem _))
  | two p q hpq u =>
    rw [gate_two_eq]
    exact submatrix_mem_unitary' _ _ (Matrix.kronecker_mem_unitary u.2 (one_mem _))
  | fanout c T hc hT =>
    rw [Matrix.mem_unitaryGroup_iff]
    ext x x'
    rw [Matrix.mul_apply, Finset.sum_eq_single (Gate.fanoutMap c T x)]
    · simp only [Gate.matrix, Matrix.star_apply, Matrix.of_apply, fanoutMap_invol c T hc,
        Matrix.one_apply]
      by_cases h : x = x'
      · subst h; simp
      · have h' : ¬ x' = x := fun e => h e.symm
        simp [h', h]
    · intro y _ hy
      have hxy : ¬ x = Gate.fanoutMap c T y := by
        intro e
        apply hy
        rw [e, fanoutMap_invol c T hc]
      simp [Gate.matrix, hxy]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma layer_matrix_mem (l : Layer W) : l.matrix ∈ Matrix.unitaryGroup (W → Bool) ℂ := by
  unfold Layer.matrix
  apply list_prod_mem
  intro g hg
  rw [List.mem_map] at hg
  obtain ⟨g, _, rfl⟩ := hg
  exact gate_matrix_mem g

lemma circuit_matrix_mem (C : Circuit W) : C.matrix ∈ Matrix.unitaryGroup (W → Bool) ℂ := by
  induction C with
  | nil => exact one_mem _
  | cons l ls ih => exact mul_mem ih (layer_matrix_mem l)

end Unitary

/-! ### Elementary estimates -/

section Est

lemma logb2_le (x : ℝ) (hx : 0 ≤ x) : Real.logb 2 x ≤ 2 * x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos h
  rw [Real.logb]
  by_cases hneg : Real.log x ≤ 0
  · have : Real.log x / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith
  · push Not at hneg
    rw [div_le_iff₀ (by linarith)]
    nlinarith

lemma abs_le_two_pow (r : ℝ) : ∃ a : ℕ, |r| ≤ (2 : ℝ) ^ a := by
  refine ⟨⌈|r|⌉₊, ?_⟩
  calc |r| ≤ (⌈|r|⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (2 : ℝ) ^ ⌈|r|⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le

/-- The tolerance used for the boosting step. -/
noncomputable def epsN (n : ℕ) : ℝ := 1 / (10 * (2 : ℝ) ^ ((n : ℝ) / 2))

lemma epsN_pos (n : ℕ) : 0 < epsN n := by
  unfold epsN; positivity

lemma two_pow_div_epsN (n : ℕ) : (2 : ℝ) ^ n / epsN n ≤ 10 * 4 ^ n := by
  have h1 : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ 2 ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]; norm_num
  rw [epsN, div_div_eq_mul_div, div_one, h4]
  have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
  nlinarith

lemma Lg_bounds (n : ℕ) :
    0 ≤ Lg ((2 : ℝ) ^ n) (epsN n) ∧ Lg ((2 : ℝ) ^ n) (epsN n) ≤ 24 * 4 ^ n := by
  have hpos : 0 < (2 : ℝ) ^ n / epsN n := div_pos (by positivity) (epsN_pos n)
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  constructor
  · unfold Lg
    exact Real.logb_nonneg (by norm_num) (by linarith)
  · unfold Lg
    have := logb2_le (2 + (2 : ℝ) ^ n / epsN n) (by linarith)
    have := two_pow_div_epsN n
    nlinarith

/-- The width bound of the shallow circuits, made explicit. -/
lemma width_bound (n : ℕ) (C : ℝ) (c : ℕ) :
    C * (((2 : ℝ) ^ n) ^ 2 * Lg ((2 : ℝ) ^ n) (epsN n) ^ 4) *
        Real.logb 2 (((2 : ℝ) ^ n) ^ 2 * Lg ((2 : ℝ) ^ n) (epsN n) ^ 4 + 2) ^ c ≤
      |C| * ((2 : ℝ) ^ (21 + 10 * n)) ^ (c + 1) := by
  obtain ⟨hL0, hL1⟩ := Lg_bounds n
  set L := Lg ((2 : ℝ) ^ n) (epsN n)
  have h4 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hB : (2 : ℝ) ^ (21 + 10 * n) = 2 ^ 21 * (4 ^ n) ^ 5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  set X := ((2 : ℝ) ^ n) ^ 2 * L ^ 4 with hX
  have hq : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 24 ^ 4 * (4 ^ n) ^ 5 := by
    rw [hX, h4]
    have : L ^ 4 ≤ (24 * 4 ^ n) ^ 4 := pow_le_pow_left₀ hL0 hL1 4
    calc (4 : ℝ) ^ n * L ^ 4 ≤ 4 ^ n * (24 * 4 ^ n) ^ 4 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 24 ^ 4 * (4 ^ n) ^ 5 := by ring
  have hP : (1 : ℝ) ≤ (4 ^ n) ^ 5 := one_le_pow₀ hq
  have hlog0 : 0 ≤ Real.logb 2 (X + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have hlog1 : Real.logb 2 (X + 2) ≤ 2 ^ (21 + 10 * n) := by
    rw [hB]
    have := logb2_le (X + 2) (by linarith)
    nlinarith
  have hX2 : X ≤ 2 ^ (21 + 10 * n) := by rw [hB]; nlinarith
  have hc1 : Real.logb 2 (X + 2) ^ c ≤ ((2 : ℝ) ^ (21 + 10 * n)) ^ c :=
    pow_le_pow_left₀ hlog0 hlog1 c
  calc C * X * Real.logb 2 (X + 2) ^ c ≤ |C| * X * Real.logb 2 (X + 2) ^ c := by
        have := le_abs_self C
        have h0 : 0 ≤ X * Real.logb 2 (X + 2) ^ c := by positivity
        nlinarith
    _ ≤ |C| * (2 ^ (21 + 10 * n) * ((2 : ℝ) ^ (21 + 10 * n)) ^ c) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
        exact mul_le_mul hX2 hc1 (by positivity) (by positivity)
    _ = |C| * ((2 : ℝ) ^ (21 + 10 * n)) ^ (c + 1) := by ring

end Est

/-! ### Counting ancillas -/

section Count

lemma add_le_two_pow (x y : ℝ) (e₁ e₂ K : ℕ) (hx : x ≤ 2 ^ e₁) (hy : y ≤ 2 ^ e₂)
    (h₁ : e₁ + 1 ≤ K) (h₂ : e₂ + 1 ≤ K) : x + y ≤ 2 ^ K := by
  have h₁' : (2 : ℝ) ^ (e₁ + 1) ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) h₁
  have h₂' : (2 : ℝ) ^ (e₂ + 1) ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) h₂
  rw [pow_succ] at h₁' h₂'
  linarith

lemma m_bound (n m a c : ℕ) (C : ℝ) (ha : |C| ≤ 2 ^ a)
    (hw : ((n + m : ℕ) : ℝ) ≤ |C| * ((2 : ℝ) ^ (21 + 10 * n)) ^ (c + 1)) :
    (m : ℝ) ≤ 2 ^ ((a + 31 * (c + 1)) * (n + 1)) := by
  have h1 : (m : ℝ) ≤ ((n + m : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h2 : |C| * ((2 : ℝ) ^ (21 + 10 * n)) ^ (c + 1) ≤
      2 ^ a * ((2 : ℝ) ^ (21 + 10 * n)) ^ (c + 1) :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  have h3 : (2 : ℝ) ^ a * ((2 : ℝ) ^ (21 + 10 * n)) ^ (c + 1) =
      2 ^ (a + (21 + 10 * n) * (c + 1)) := by
    rw [← pow_mul, ← pow_add]
  have h4 : a + (21 + 10 * n) * (c + 1) ≤ (a + 31 * (c + 1)) * (n + 1) := by nlinarith
  have h5 : (2 : ℝ) ^ (a + (21 + 10 * n) * (c + 1)) ≤ 2 ^ ((a + 31 * (c + 1)) * (n + 1)) :=
    pow_le_pow_right₀ (by norm_num) h4
  linarith

lemma m'_bound (n m m' K₁ b₁ b₂ c₂ : ℕ) (C₁ C₂ : ℝ) (h₁ : |C₁| ≤ 2 ^ b₁) (h₂ : |C₂| ≤ 2 ^ b₂)
    (hm : (m : ℝ) ≤ 2 ^ (K₁ * (n + 1)))
    (hm' : (m' : ℝ) ≤ C₁ * m * Real.logb 2 m + C₂ * 4 ^ n * Real.logb 2 ((4 : ℝ) ^ n + 2) ^ c₂) :
    (m' : ℝ) ≤ 2 ^ ((b₁ + b₂ + 2 * K₁ + 3 * c₂ + 5) * (n + 1)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlogm0 : 0 ≤ Real.logb 2 (m : ℝ) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
  have hlogm1 : Real.logb 2 (m : ℝ) ≤ 2 * m := logb2_le _ hm0
  have hq : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hlog0 : 0 ≤ Real.logb 2 ((4 : ℝ) ^ n + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have hlog1 : Real.logb 2 ((4 : ℝ) ^ n + 2) ≤ 2 ^ (2 * n + 3) := by
    have := logb2_le ((4 : ℝ) ^ n + 2) (by linarith)
    have e : (2 : ℝ) ^ (2 * n + 3) = 8 * 4 ^ n := by
      rw [pow_add, pow_mul]; norm_num; ring
    rw [e]; nlinarith
  -- first term
  have t1 : C₁ * m * Real.logb 2 m ≤ 2 ^ (b₁ + 1 + 2 * (K₁ * (n + 1))) := by
    have a1 : C₁ * m * Real.logb 2 m ≤ |C₁| * m * (2 * m) := by
      have : C₁ * m * Real.logb 2 m ≤ |C₁| * (m * Real.logb 2 m) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self C₁) (mul_nonneg hm0 hlogm0)
      have : m * Real.logb 2 m ≤ m * (2 * m) := mul_le_mul_of_nonneg_left hlogm1 hm0
      nlinarith [abs_nonneg C₁]
    have a2 : |C₁| * m * (2 * m) ≤ 2 ^ b₁ * 2 ^ (K₁ * (n + 1)) * (2 * 2 ^ (K₁ * (n + 1))) := by
      have hm2 : (m : ℝ) * m ≤ 2 ^ (K₁ * (n + 1)) * 2 ^ (K₁ * (n + 1)) :=
        mul_le_mul hm hm hm0 (by positivity)
      have : |C₁| * m * (2 * m) = 2 * |C₁| * (m * m) := by ring
      rw [this]
      have : (2 : ℝ) ^ b₁ * 2 ^ (K₁ * (n + 1)) * (2 * 2 ^ (K₁ * (n + 1))) =
          2 * 2 ^ b₁ * (2 ^ (K₁ * (n + 1)) * 2 ^ (K₁ * (n + 1))) := by ring
      rw [this]
      exact mul_le_mul (by linarith) hm2 (by positivity) (by positivity)
    have a3 : (2 : ℝ) ^ b₁ * 2 ^ (K₁ * (n + 1)) * (2 * 2 ^ (K₁ * (n + 1))) =
        2 ^ (b₁ + 1 + 2 * (K₁ * (n + 1))) := by
      rw [pow_add, pow_add, pow_one, two_mul (K₁ * (n + 1)), pow_add]; ring
    linarith
  -- second term
  have t2 : C₂ * 4 ^ n * Real.logb 2 ((4 : ℝ) ^ n + 2) ^ c₂ ≤
      2 ^ (b₂ + 2 * n + (2 * n + 3) * c₂) := by
    have hc : Real.logb 2 ((4 : ℝ) ^ n + 2) ^ c₂ ≤ ((2 : ℝ) ^ (2 * n + 3)) ^ c₂ :=
      pow_le_pow_left₀ hlog0 hlog1 c₂
    have a1 : C₂ * 4 ^ n * Real.logb 2 ((4 : ℝ) ^ n + 2) ^ c₂ ≤
        |C₂| * 4 ^ n * Real.logb 2 ((4 : ℝ) ^ n + 2) ^ c₂ := by
      have h0 : 0 ≤ (4 : ℝ) ^ n * Real.logb 2 ((4 : ℝ) ^ n + 2) ^ c₂ := by positivity
      have := le_abs_self C₂
      nlinarith
    have a2 : |C₂| * 4 ^ n * Real.logb 2 ((4 : ℝ) ^ n + 2) ^ c₂ ≤
        2 ^ b₂ * 4 ^ n * ((2 : ℝ) ^ (2 * n + 3)) ^ c₂ := by
      apply mul_le_mul _ hc (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h₂ (by positivity)
    have a3 : (2 : ℝ) ^ b₂ * 4 ^ n * ((2 : ℝ) ^ (2 * n + 3)) ^ c₂ =
        2 ^ (b₂ + 2 * n + (2 * n + 3) * c₂) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    linarith
  have := add_le_two_pow _ _ _ _ ((b₁ + b₂ + 2 * K₁ + 3 * c₂ + 5) * (n + 1)) t1 t2
    (by nlinarith) (by nlinarith)
  linarith

end Count

end CDU

open CDU in
/-- Corollary 7.2 (the formal form of the headline Theorem 1.1). -/
theorem solution :
    (∃ d₀ c : ℕ, ∀ (n : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ),
      ∃ (m : ℕ) (D : Circuit (Fin n ⊕ Fin m)),
        m ≤ 2 ^ (c * (n + 1)) ∧ D.depth ≤ d₀ ∧
        CleanlyImplements D (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ∧
    (∃ C c : ℕ, ∀ (n : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ),
      ∃ (m : ℕ) (D : Circuit (Fin n ⊕ Fin m)),
        m ≤ 2 ^ (c * (n + 1)) ∧ D.IsStandard ∧ D.depth ≤ C * (n + 1) ∧
        CleanlyImplements D (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  obtain ⟨_, d₀, C, c, hsh⟩ := all_unitaries_shallow
  obtain ⟨C₀, C₁, C₂, c₂, hboost⟩ := exact_boost
  obtain ⟨a, ha⟩ := abs_le_two_pow C
  obtain ⟨b₁, hb₁⟩ := abs_le_two_pow C₁
  obtain ⟨b₂, hb₂⟩ := abs_le_two_pow C₂
  set K₁ := a + 31 * (c + 1) with hK₁
  set K₂ := b₁ + b₂ + 2 * K₁ + 3 * c₂ + 5 with hK₂
  have part1 : ∀ (n : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ),
      ∃ (m : ℕ) (D : Circuit (Fin n ⊕ Fin m)),
        m ≤ 2 ^ (K₂ * (n + 1)) ∧ D.depth ≤ 3 * d₀ + C₀ ∧
        CleanlyImplements D (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    intro n U
    obtain ⟨m, D, hdep, _, hwidth, himp⟩ := hsh n (epsN n) (epsN_pos n) U
    have hzb : ‖(U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - zeroBlock D‖ ≤
        1 / (10 * (2 : ℝ) ^ ((n : ℝ) / 2)) := (norm_sub_zeroBlock_le D _).trans himp
    obtain ⟨m', D', hz', hm', hd'⟩ := hboost n m D U hzb
    refine ⟨m', D', ?_, by omega, clean_of_zeroBlock D' _ (circuit_matrix_mem D') U.2 hz'⟩
    have hmR := m_bound n m a c C ha (hwidth.trans (width_bound n C c))
    have := m'_bound n m m' K₁ b₁ b₂ c₂ C₁ C₂ hb₁ hb₂ hmR hm'
    exact_mod_cast this
  refine ⟨⟨3 * d₀ + C₀, K₂, part1⟩, ?_⟩
  obtain ⟨Cq, hq⟩ := qacf_to_standard
  refine ⟨Cq * (3 * d₀ + C₀) * (K₂ + 1), K₂, fun n U => ?_⟩
  obtain ⟨m', D', hm', hd', hcl⟩ := part1 n U
  obtain ⟨D'', hstd, hmat, hdep⟩ := hq (Fin n ⊕ Fin m') D'
  refine ⟨m', D'', hm', hstd, ?_, ?_⟩
  · have hcard : Fintype.card (Fin n ⊕ Fin m') + 1 ≤ 2 ^ (K₂ * (n + 1) + 1) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      have h1 : n + 1 ≤ 2 ^ (K₂ * (n + 1)) := by
        have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
        have : 2 ^ (n + 1) ≤ 2 ^ (K₂ * (n + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        omega
      rw [pow_succ]
      omega
    have hclog : Nat.clog 2 (Fintype.card (Fin n ⊕ Fin m') + 1) ≤ K₂ * (n + 1) + 1 :=
      Nat.clog_le_of_le_pow hcard
    calc D''.depth ≤ Cq * D'.depth * Nat.clog 2 (Fintype.card (Fin n ⊕ Fin m') + 1) := hdep
      _ ≤ Cq * (3 * d₀ + C₀) * (K₂ * (n + 1) + 1) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hd') hclog
      _ ≤ Cq * (3 * d₀ + C₀) * (K₂ + 1) * (n + 1) := by
          rw [Nat.mul_assoc (Cq * (3 * d₀ + C₀))]
          apply Nat.mul_le_mul_left
          nlinarith
  · unfold CleanlyImplements at hcl ⊢
    rw [hmat]
    exact hcl

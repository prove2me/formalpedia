-- Prove2me | solution 1 for LeeYangGap.SpectralGap.partition_zero_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:21:56.303813+00:00
-- url     : https://prove2.me/submissions/c07762e9-7050-496a-904e-64a26dcffb2b

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem PE_ofFn_prod_apply {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (M : ℕ) (A : Fin (M+1) → Matrix ι ι ℂ) (i j : ι),
    (List.ofFn A).prod i j = ∑ x : Fin (M+1) → ι, (if x 0 = i then (1:ℂ) else 0) *
      ∏ m : Fin (M+1), A m (x m) (if h : m.val + 1 < M + 1 then x ⟨m.val+1, h⟩ else j) := by
  intro M
  induction M with
  | zero =>
    intro A i j
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [Finset.sum_ite_eq']
  | succ M ih =>
    intro A i j
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih (fun m => A m.succ)]
    rw [← (Fin.consEquiv (fun _ : Fin (M+2) => ι)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ (n := M+1)]
    have h2 : ∀ (x : Fin (M+1) → ι) (m : Fin (M+1)), (if h : (m.succ : Fin (M+2)).val + 1 < M + 1 + 1 then
          (Fin.cons i x : Fin (M+2) → ι) ⟨(m.succ : Fin (M+2)).val + 1, h⟩ else j) =
          (if h : m.val + 1 < M + 1 then x ⟨m.val+1, h⟩ else j) := by
      intro x m
      by_cases hm : m.val + 1 < M + 1
      · rw [dif_pos (by simp; omega), dif_pos hm]
        have : (⟨(m.succ : Fin (M+2)).val + 1, by simp; omega⟩ : Fin (M+2)) =
          (⟨m.val+1, hm⟩ : Fin (M+1)).succ := by ext; simp
        rw [this, Fin.cons_succ]
      · rw [dif_neg (by simp; omega), dif_neg hm]
    have h1 : ∀ (x : Fin (M+1) → ι), (if h : (0 : Fin (M+2)).val + 1 < M + 1 + 1 then
          (Fin.cons i x : Fin (M+2) → ι) ⟨(0:Fin (M+2)).val + 1, h⟩ else j) = x 0 := by
      intro x
      rw [dif_pos (by simp)]
      exact Fin.cons_one _ _
    conv_rhs => rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true, one_mul, Fin.cons_succ, h1, h2]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (x 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp

theorem PE_trace_ofFn {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (A : Fin (M+1) → Matrix ι ι ℂ) :
    Matrix.trace (List.ofFn A).prod =
      ∑ x : Fin (M+1) → ι, ∏ m : Fin (M+1), A m (x m) (x (nextLayer m)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [PE_ofFn_prod_apply M A]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (x 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true, one_mul]
  refine Finset.prod_congr rfl (fun m _ => ?_)
  congr 1
  by_cases hm : m.val + 1 < M + 1
  · rw [dif_pos hm]; congr 1; ext; simp [nextLayer, Nat.mod_eq_of_lt hm]
  · rw [dif_neg hm]; congr 1; ext
    have : m.val + 1 = M + 1 := by omega
    simp [nextLayer, this]

theorem PE_list_cyc {X : Type*} {R : Type*} [Monoid R] (P : R) (f : X → R) :
    ∀ l : List X, (l.map (fun a => P * f a)).prod * P = P * (l.map (fun a => f a * P)).prod
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, PE_list_cyc P f l]
    simp only [mul_assoc]

theorem PE_trace_cyc {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    (P : Matrix ι ι ℂ) (f : X → Matrix ι ι ℂ) (l : List X) :
    Matrix.trace (l.map (fun a => P * f a)).prod = Matrix.trace (l.map (fun a => f a * P)).prod := by
  cases l with
  | nil => simp
  | cons a l =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, PE_list_cyc P f l, ← mul_assoc]

theorem PE_eval {n : ℕ} (B : LeeYangGap.SpectralGap.System n) (β : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (y : LayerVariables n M) :
    trotterPartition B β M y = MvPolynomial.eval y (partitionPolynomial B β M) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  unfold trotterPartition partitionPolynomial
  simp only []
  set L := layerL B (stepSize β (M+1))
  have h1 : (List.ofFn (fun m : Fin (M+1) => L * layerD y m * Lᴴ)) =
      (List.finRange (M+1)).map (fun m => L * (layerD y m * Lᴴ)) := by
    rw [List.ofFn_eq_map]; simp [mul_assoc]
  rw [h1, PE_trace_cyc, ← List.ofFn_eq_map, PE_trace_ofFn]
  simp only [map_sum, map_prod, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun m _ => ?_))
  rw [mul_assoc, layerD, Matrix.diagonal_mul, mul_comm]


theorem PE_layerL_unit {n : ℕ} (B : System n) (ε : ℝ) : IsUnit (layerL B ε) := by
  unfold layerL
  apply List.prod_isUnit
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  exact Matrix.isUnit_exp _

theorem PE_Z0 {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    trotterPartition B β M 0 =
      ((∑ a : Config n, ‖layerL B (stepSize β M) a (fun _ => 0)‖ ^ 2 : ℝ) : ℂ) ^ M := by
  rw [PE_eval B β M hM]
  unfold partitionPolynomial
  simp only [map_sum, map_prod, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
    Pi.zero_apply]
  set L := layerL B (stepSize β M)
  rw [Finset.sum_eq_single (fun _ => fun _ => 0)]
  · simp only [Fin.val_zero, pow_zero, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.conjTranspose_apply, RCLike.star_def]
    exact Complex.conj_mul' _
  · intro x _ hx
    have : ∃ m i, x m i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (funext fun m => funext fun i => hc m i)
    obtain ⟨m, i, hmi⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ m)
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have : (x m i).val = 1 := by
      have := (x m i).isLt; have h2 : (x m i).val ≠ 0 := fun h => hmi (Fin.ext h); omega
    rw [this]; simp
  · simp

theorem PE_col_pos {n : ℕ} (B : System n) (ε : ℝ) :
    0 < ∑ a : Config n, ‖layerL B ε a (fun _ => 0)‖ ^ 2 := by
  set L := layerL B ε
  have hu := (Matrix.isUnit_iff_isUnit_det L).1 (PE_layerL_unit B ε)
  by_contra hc
  push Not at hc
  have hz : ∀ a, L a (fun _ => 0) = 0 := by
    intro a
    have h0 : ∑ a : Config n, ‖L a (fun _ => 0)‖ ^ 2 = 0 :=
      le_antisymm hc (Finset.sum_nonneg (fun _ _ => by positivity))
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h0 a (Finset.mem_univ a)
    simpa using this
  have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul L hu) (fun _ => 0)) (fun _ => 0)
  rw [Matrix.mul_apply] at h1
  simp [hz] at h1

theorem PE_zero_pos {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) :
    0 < (trotterPartition B β M 0).re ∧ (trotterPartition B β M 0).im = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · unfold trotterPartition
    simp only [List.ofFn_zero, List.prod_nil, Matrix.trace_one]
    have : ((Fintype.card (Config n) : ℕ) : ℂ) = ((Fintype.card (Config n) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by exact_mod_cast Fintype.card_pos, rfl⟩
  · rw [PE_Z0 B β M hM, ← Complex.ofReal_pow]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
    exact pow_pos (PE_col_pos B _) M

theorem solution {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) :
    0 < (trotterPartition B β M 0).re ∧ (trotterPartition B β M 0).im = 0 :=
  PE_zero_pos B β M

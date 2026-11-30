-- Prove2me | solution 1 for LeeYangGap.SpectralGap.one_step_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:34:51.528251+00:00
-- url     : https://prove2.me/submissions/ac657c35-b9f7-4ef8-a0c5-755e3a17978e

import Mathlib
import Theorems.hex_10.hex_1e.Thm_LeeYangGap_SpectralGap_bond_basic
import Theorems.hex_62.hex_8e.Thm_LeeYangGap_SpectralGap_field_basic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace OSAux

section generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_one_le' : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℂ)
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
  nlinarith [norm_nonneg (1 : Matrix ι ι ℂ)]

theorem wperm_norm (e : ι ≃ ι) (d : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ x, ‖d x‖ ≤ C) (M : Matrix ι ι ℂ) (hM : ∀ x y, M x y = if y = e x then d x else 0) :
    ‖M‖ ≤ C := by
  set P : Matrix ι ι ℂ := fun x y => if y = e x then 1 else 0 with hP
  have hMP : M = Matrix.diagonal d * P := by
    ext x y
    rw [Matrix.diagonal_mul, hM]
    simp only [hP]
    split_ifs <;> simp
  have hPe : ∀ x y, P x y = if y = e x then 1 else 0 := fun _ _ => rfl
  have hPP : Pᴴ * P = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, hPe]
    rw [Finset.sum_eq_single (e.symm x)]
    · simp only [Equiv.apply_symm_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
    · intro z _ hz
      have : x ≠ e z := by
        intro h; apply hz; rw [h]; simp
      simp [this]
    · simp
  have hPn : ‖P‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self P
    rw [hPP] at h
    have := norm_one_le' (ι := ι)
    nlinarith [norm_nonneg P]
  have hDn : ‖Matrix.diagonal d‖ ≤ C := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hC).mpr hd
  rw [hMP]
  calc ‖Matrix.diagonal d * P‖ ≤ ‖Matrix.diagonal d‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ C * 1 := by gcongr
    _ = C := mul_one C

theorem exp_rem (x : Matrix ι ι ℂ) :
    ‖mexp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖x‖)
  rw [← Real.exp_eq_exp_ℝ] at hr
  have hs2 := (hasSum_nat_add_iff' 2).mpr hs
  have hr2 := (hasSum_nat_add_iff' 2).mpr hr
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, zero_add] at hs2 hr2
  have key := hs2.norm_le_of_bounded hr2 (fun k => by
    rw [norm_smul, smul_eq_mul]
    gcongr
    · simp
    · exact norm_pow_le' x (by omega))
  have e : mexp x - 1 - x = NormedSpace.exp x - (1 + x) := by unfold mexp; abel
  rw [e]; linarith [key]

theorem norm_exp_le' (x : Matrix ι ι ℂ) : ‖mexp x‖ ≤ Real.exp ‖x‖ := by
  have h := exp_rem x
  have h1 := norm_one_le' (ι := ι)
  calc ‖mexp x‖ = ‖(mexp x - 1 - x) + 1 + x‖ := by congr 1; abel
    _ ≤ ‖mexp x - 1 - x‖ + ‖(1 : Matrix ι ι ℂ)‖ + ‖x‖ := norm_add₃_le
    _ ≤ _ := by linarith

theorem prod_exp_lin (Bs : List (Matrix ι ι ℂ)) :
    ‖(Bs.map mexp).prod - 1 - Bs.sum‖ ≤
        Real.exp (Bs.map (fun B => ‖B‖)).sum - 1 - (Bs.map (fun B => ‖B‖)).sum ∧
      ‖(Bs.map mexp).prod‖ ≤ Real.exp (Bs.map (fun B => ‖B‖)).sum := by
  induction Bs with
  | nil => simp [norm_one_le']
  | cons B Bs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set X := mexp B
    set Y := (Bs.map mexp).prod
    set v := Bs.sum
    set s := ‖B‖
    set t := (Bs.map (fun B => ‖B‖)).sum
    have hX := exp_rem B
    have hXn := norm_exp_le' B
    have hv : ‖v‖ ≤ t := by
      simp only [v, t]
      clear ih1 ih2 hX hXn X Y
      induction Bs with
      | nil => simp
      | cons C Cs ihc =>
        simp only [List.sum_cons, List.map_cons]
        exact (norm_add_le _ _).trans (by linarith)
    have hs0 : 0 ≤ s := norm_nonneg _
    have ht0 : 0 ≤ t := (norm_nonneg _).trans hv
    have hY1 : ‖Y - 1‖ ≤ Real.exp t - 1 := by
      calc ‖Y - 1‖ = ‖(Y - 1 - v) + v‖ := by congr 1; abel
        _ ≤ ‖Y - 1 - v‖ + ‖v‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have het := Real.exp_pos t
    have hes := Real.exp_pos s
    constructor
    · calc ‖X * Y - 1 - (B + v)‖ = ‖(X - 1 - B) * Y + (Y - 1 - v) + B * (Y - 1)‖ := by
            congr 1; noncomm_ring
        _ ≤ ‖(X - 1 - B) * Y‖ + ‖Y - 1 - v‖ + ‖B * (Y - 1)‖ := norm_add₃_le
        _ ≤ ‖X - 1 - B‖ * ‖Y‖ + ‖Y - 1 - v‖ + ‖B‖ * ‖Y - 1‖ := by
            gcongr <;> exact norm_mul_le _ _
        _ ≤ (Real.exp s - 1 - s) * Real.exp t + (Real.exp t - 1 - t) + s * (Real.exp t - 1) := by
            gcongr
            · linarith [Real.add_one_le_exp s]
        _ = Real.exp (s + t) - 1 - (s + t) := by rw [Real.exp_add]; ring
    · calc ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := norm_mul_le _ _
        _ ≤ Real.exp s * Real.exp t := by gcongr
        _ = Real.exp (s + t) := (Real.exp_add s t).symm

end generic
theorem pZ_star (a : Fin 2) : star (DrezetGHZ.pauliZ a a) = DrezetGHZ.pauliZ a a := by
  fin_cases a <;> simp [DrezetGHZ.pauliZ]

theorem pZ_sq (a : Fin 2) : star (DrezetGHZ.pauliZ a a) * DrezetGHZ.pauliZ a a = 1 := by
  fin_cases a <;> simp [DrezetGHZ.pauliZ]

theorem pZ_off (a b : Fin 2) (hab : a ≠ b) : DrezetGHZ.pauliZ a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [DrezetGHZ.pauliZ]

theorem Z_diag {n : ℕ} (i : Fin n) :
    (Z i : QOp n) = Matrix.diagonal (fun x => DrezetGHZ.pauliZ (x i) (x i)) := by
  ext x y
  simp only [Z, atSite, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    by_cases hji : j = i
    · subst hji
      simp [pZ_off _ _ hj]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hj]), mul_zero]

theorem Z_herm {n : ℕ} (i : Fin n) : (Z i : QOp n).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Z_diag, Matrix.diagonal_conjTranspose]
  congr 1; funext x; exact pZ_star _

theorem Z_norm_le {n : ℕ} (i : Fin n) : ‖(Z i : QOp n)‖ ≤ 1 := by
  have hZZ : (Z i : QOp n)ᴴ * Z i = 1 := by
    rw [Z_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext x; exact pZ_sq _
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (Z i : QOp n)
  rw [hZZ] at h
  have := norm_one_le' (ι := Config n)
  nlinarith [norm_nonneg (Z i : QOp n)]

theorem F_herm (n : ℕ) : (fieldSum n).IsHermitian := by
  unfold Matrix.IsHermitian fieldSum
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun i _ => Z_herm i)

theorem F_norm (n : ℕ) : ‖fieldSum n‖ ≤ n := by
  unfold fieldSum
  calc ‖∑ i : Fin n, (Z i : QOp n)‖ ≤ ∑ i : Fin n, ‖(Z i : QOp n)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => Z_norm_le i)
    _ = n := by simp

theorem herm_rsmul {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal]

theorem exp_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) : (mexp ((r : ℂ) • A)).IsHermitian :=
  Matrix.IsHermitian.exp (herm_rsmul r A hA)

theorem exp_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    mexp (-A) * mexp A = 1 := by
  unfold mexp
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl A)), neg_add_cancel,
    NormedSpace.exp_zero]

theorem rev_prod_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} (l : List α)
    (f g : α → Matrix ι ι ℂ) (hfg : ∀ a, g a * f a = 1) :
    (l.reverse.map g).prod * (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Matrix.mul_one]
    calc (l.reverse.map g).prod * g a * (f a * (l.map f).prod)
        = (l.reverse.map g).prod * (g a * f a) * (l.map f).prod := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hfg, Matrix.mul_one, ih]

theorem Eg_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp a - 1 - a ≤ Real.exp b - 1 - b := by
  have h1 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (b - a)
  have h3 : 1 ≤ Real.exp a := Real.one_le_exp ha
  nlinarith

theorem Eg_sq {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) : Real.exp x - 1 - x ≤ x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx)
  exact (le_abs_self _).trans this

theorem bond_norm_sum {n : ℕ} (ε : ℝ) (hε : 0 < ε) (c : ℂ) (hc : ‖c‖ = ε / 2) (B : System n)
    (hLY : IsLeeYang B) :
    (B.map (fun b => ‖c • bondHamiltonian b‖)).sum ≤ ε / 2 * (3 * weight B) := by
  unfold weight
  induction B with
  | nil => simp
  | cons b B ih =>
    have hb : b.Admissible := hLY b (by simp)
    have hB : IsLeeYang B := fun b' hb' => hLY b' (by simp [hb'])
    simp only [List.map_cons, List.sum_cons]
    have h1 : ‖c • bondHamiltonian b‖ ≤ ε / 2 * (3 * b.wz) := by
      rw [norm_smul, hc]
      exact mul_le_mul_of_nonneg_left ((bond_basic b).2 hb).2 (by linarith)
    have := ih hB
    linarith

theorem ham_sum {n : ℕ} (c : ℂ) (B : System n) :
    (B.map (fun b => c • bondHamiltonian b)).sum = c • hamiltonian B := by
  unfold hamiltonian
  induction B with
  | nil => simp
  | cons b B ih => simp [ih, smul_add]


theorem prod_split3 {n : ℕ} {l r : Fin n} (hlr : l ≠ r) (A B : ℂ) (C : Fin n → ℂ) :
    ∏ j, (if j = l then A else if j = r then B else C j) =
      A * B * ∏ j, (if j = l ∨ j = r then 1 else C j) := by
  have h : ∀ j, (if j = l then A else if j = r then B else C j) =
      (if j = l then A else 1) * ((if j = r then B else 1) * (if j = l ∨ j = r then 1 else C j)) := by
    intro j
    by_cases h1 : j = l
    · subst h1; simp [hlr]
    · by_cases h2 : j = r
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp [mul_assoc]

theorem sum_split {n : ℕ} {l r : Fin n} (hlr : l ≠ r) (G : Fin 2 → Fin 2 → ℂ)
    (g : Fin n → Fin 2 → ℂ) :
    ∑ z : Config n, G (z l) (z r) * ∏ j, (if j = l ∨ j = r then 1 else g j (z j)) =
      (∑ a, ∑ b, G a b) * ∏ j, (if j = l ∨ j = r then 1 else ∑ c, g j c) := by
  have key : ∀ a b : Fin 2, ∑ z : Config n, ∏ j, (if j = l then (if z j = a then (1:ℂ) else 0)
      else if j = r then (if z j = b then 1 else 0) else g j (z j)) =
      ∏ j, (if j = l ∨ j = r then 1 else ∑ c, g j c) := by
    intro a b
    have := (Fintype.prod_sum (fun (j : Fin n) (c : Fin 2) => if j = l then (if c = a then (1:ℂ) else 0)
      else if j = r then (if c = b then 1 else 0) else g j c)).symm
    rw [this]
    have h2 : ∀ j : Fin n, (∑ c : Fin 2, (if j = l then (if c = a then (1:ℂ) else 0)
      else if j = r then (if c = b then 1 else 0) else g j c)) =
        (if j = l then 1 else if j = r then 1 else ∑ c, g j c) := by
      intro j; split_ifs <;> simp
    rw [Finset.prod_congr rfl (fun j _ => h2 j), prod_split3 hlr]
    simp
  have step1 : ∀ z : Config n, G (z l) (z r) * ∏ j, (if j = l ∨ j = r then 1 else g j (z j)) =
      ∑ a, ∑ b, G a b * ∏ j, (if j = l then (if z j = a then (1:ℂ) else 0)
        else if j = r then (if z j = b then 1 else 0) else g j (z j)) := by
    intro z
    rw [Finset.sum_eq_single (z l), Finset.sum_eq_single (z r)]
    · congr 1
      apply Finset.prod_congr rfl; intro j _
      by_cases h1 : j = l
      · subst h1; simp
      · by_cases h2 : j = r
        · subst h2; simp [h1]
        · simp [h1, h2]
    · intro b _ hb
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hlr.symm, Ne.symm hb]), mul_zero]
    · simp
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [Ne.symm ha]), mul_zero]
    · simp
  simp_rw [step1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Config n), ← Finset.mul_sum, key, ← Finset.sum_mul]

theorem atSite_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (A B : Operator (Fin 2)) (x y : Config n) :
    (atSite i A * atSite j B) x y = A (x i) (y i) * B (x j) (y j) *
      ∏ k, (if k = i ∨ k = j then 1 else if x k = y k then 1 else 0) := by
  rw [Matrix.mul_apply]
  have hrw : ∀ z : Config n, atSite i A x z * atSite j B z y =
      (A (x i) (z i) * (if z i = y i then 1 else 0) * ((if x j = z j then 1 else 0) * B (z j) (y j))) *
        ∏ k, (if k = i ∨ k = j then 1 else (if x k = z k then (1:ℂ) else 0) * (if z k = y k then 1 else 0)) := by
    intro z
    simp only [atSite]
    have e1 : ∏ k, (if k = i then (1:ℂ) else if x k = z k then 1 else 0) =
        ∏ k, (if k = i then 1 else if k = j then (if x j = z j then 1 else 0) else
          (if x k = z k then 1 else 0)) := by
      apply Finset.prod_congr rfl; intro k _; split_ifs <;> simp_all
    have e2 : ∏ k, (if k = j then (1:ℂ) else if z k = y k then 1 else 0) =
        ∏ k, (if k = i then (if z i = y i then 1 else 0) else if k = j then 1 else
          (if z k = y k then 1 else 0)) := by
      apply Finset.prod_congr rfl; intro k _
      by_cases h1 : k = i
      · subst h1; simp [hij]
      · split_ifs <;> simp_all
    rw [e1, e2, prod_split3 hij, prod_split3 hij]
    rw [show (∏ k, (if k = i ∨ k = j then (1:ℂ) else (if x k = z k then 1 else 0) * (if z k = y k then 1 else 0))) =
      (∏ k, (if k = i ∨ k = j then (1:ℂ) else (if x k = z k then 1 else 0))) *
        ∏ k, (if k = i ∨ k = j then (1:ℂ) else (if z k = y k then 1 else 0)) by
      rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro k _; split_ifs <;> simp]
    ring
  simp_rw [hrw]
  rw [sum_split hij (fun a b => A (x i) a * (if a = y i then 1 else 0) * ((if x j = b then 1 else 0) * B b (y j)))
    (fun k c => (if x k = c then (1:ℂ) else 0) * (if c = y k then 1 else 0))]
  congr 1
  · simp [Finset.sum_ite_eq', Finset.sum_ite_eq]
  · apply Finset.prod_congr rfl; intro k _
    split_ifs with h1 h2
    · rfl
    · simp [h2]
    · rw [Finset.sum_eq_zero]; intro c _; split_ifs <;> simp_all

/-- local 4-index kernel of a bond Hamiltonian -/
def h4 {n : ℕ} (b : Bond n) (a d c e : Fin 2) : ℂ :=
  (-b.wz : ℂ) * (DrezetGHZ.pauliZ a c * DrezetGHZ.pauliZ d e) +
  (b.wx : ℂ) * (DrezetGHZ.pauliX a c * DrezetGHZ.pauliX d e) +
  (b.wy : ℂ) * (DrezetGHZ.pauliY a c * DrezetGHZ.pauliY d e) +
  (b.wxy : ℂ) * (DrezetGHZ.pauliX a c * DrezetGHZ.pauliY d e) +
  (b.wyx : ℂ) * (DrezetGHZ.pauliY a c * DrezetGHZ.pauliX d e)

theorem bond_entry {n : ℕ} (b : Bond n) (x y : Config n) :
    bondHamiltonian b x y = h4 b (x b.left) (x b.right) (y b.left) (y b.right) *
      ∏ k, (if k = b.left ∨ k = b.right then 1 else if x k = y k then 1 else 0) := by
  simp only [bondHamiltonian, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Z, X, Y,
    atSite_mul b.distinct, h4]
  ring

def nb (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

theorem nb_nb (a : Fin 2) : nb (nb a) = a := by fin_cases a <;> rfl

theorem nb_ne (a : Fin 2) : nb a ≠ a := by fin_cases a <;> decide

def flp {n : ℕ} (i j : Fin n) (x : Config n) : Config n :=
  fun k => if k = i ∨ k = j then nb (x k) else x k

theorem flp_inv {n : ℕ} (i j : Fin n) : Function.Involutive (flp i j) := by
  intro x; funext k
  by_cases hk : k = i ∨ k = j
  · simp [flp, hk, nb_nb]
  · simp [flp, hk]

theorem h4_zero {n : ℕ} (b : Bond n) (a d c e : Fin 2) (h1 : ¬ (c = a ∧ e = d))
    (h2 : ¬ (c = nb a ∧ e = nb d)) : h4 b a d c e = 0 := by
  fin_cases a <;> fin_cases d <;> fin_cases c <;> fin_cases e <;>
    simp_all [h4, nb, DrezetGHZ.pauliX, DrezetGHZ.pauliY, DrezetGHZ.pauliZ]

theorem h4_norm {n : ℕ} (b : Bond n) (hb : b.Admissible) (a d : Fin 2) :
    ‖h4 b a d (nb a) (nb d)‖ ≤ 2 * b.wz := by
  unfold Bond.Admissible at hb
  have s1 := Real.sqrt_nonneg ((b.wx - b.wy)^2 + (b.wxy + b.wyx)^2)
  have s2 := Real.sqrt_nonneg ((b.wx + b.wy)^2 + (b.wxy - b.wyx)^2)
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  fin_cases a <;> fin_cases d
  · have : √((h4 b 0 0 (nb 0) (nb 0)).re ^ 2 + (h4 b 0 0 (nb 0) (nb 0)).im ^ 2) =
        √((b.wx - b.wy)^2 + (b.wxy + b.wyx)^2) := by
      congr 1; simp [h4, nb, DrezetGHZ.pauliX, DrezetGHZ.pauliY, DrezetGHZ.pauliZ]; ring
    simp only [Fin.zero_eta, Fin.isValue] at this ⊢
    rw [this]; linarith
  · have : √((h4 b 0 1 (nb 0) (nb 1)).re ^ 2 + (h4 b 0 1 (nb 0) (nb 1)).im ^ 2) =
        √((b.wx + b.wy)^2 + (b.wxy - b.wyx)^2) := by
      congr 1; simp [h4, nb, DrezetGHZ.pauliX, DrezetGHZ.pauliY, DrezetGHZ.pauliZ]; ring
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at this ⊢
    rw [this]; linarith
  · have : √((h4 b 1 0 (nb 1) (nb 0)).re ^ 2 + (h4 b 1 0 (nb 1) (nb 0)).im ^ 2) =
        √((b.wx + b.wy)^2 + (b.wxy - b.wyx)^2) := by
      congr 1; simp [h4, nb, DrezetGHZ.pauliX, DrezetGHZ.pauliY, DrezetGHZ.pauliZ]; ring
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at this ⊢
    rw [this]; linarith
  · have : √((h4 b 1 1 (nb 1) (nb 1)).re ^ 2 + (h4 b 1 1 (nb 1) (nb 1)).im ^ 2) =
        √((b.wx - b.wy)^2 + (b.wxy + b.wyx)^2) := by
      congr 1; simp [h4, nb, DrezetGHZ.pauliX, DrezetGHZ.pauliY, DrezetGHZ.pauliZ]; ring
    simp only [Fin.mk_one, Fin.isValue] at this ⊢
    rw [this]; linarith


theorem comm_bond {n : ℕ} (b : Bond n) (hb : b.Admissible) (S : Finset (Fin n)) :
    ‖bondHamiltonian b * zProduct S - zProduct S * bondHamiltonian b‖ ≤ 4 * b.wz := by
  set i := b.left
  set j := b.right
  set s : Config n → ℂ := fun x => ∏ k ∈ S, if x k = 0 then (1 : ℂ) else -1 with hs
  have hsn : ∀ x, ‖s x‖ = 1 := by
    intro x
    simp only [hs, norm_prod]
    apply Finset.prod_eq_one
    intro k _
    split_ifs <;> simp
  have hwz : 0 ≤ b.wz := ((bond_basic b).2 hb).1
  set e : Equiv.Perm (Config n) := (flp_inv i j).toPerm with he
  have hee : ∀ x, e x = flp i j x := fun x => rfl
  refine wperm_norm e (fun x => h4 b (x i) (x j) (nb (x i)) (nb (x j)) * (s (flp i j x) - s x))
    (4 * b.wz) (by linarith) ?_ _ ?_
  · intro x
    rw [norm_mul]
    have h1 := h4_norm b hb (x i) (x j)
    have h2 : ‖s (flp i j x) - s x‖ ≤ 2 := by
      calc ‖s (flp i j x) - s x‖ ≤ ‖s (flp i j x)‖ + ‖s x‖ := norm_sub_le _ _
        _ = 2 := by rw [hsn, hsn]; norm_num
    calc ‖h4 b (x i) (x j) (nb (x i)) (nb (x j))‖ * ‖s (flp i j x) - s x‖ ≤ (2 * b.wz) * 2 :=
          mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
      _ = 4 * b.wz := by ring
  · intro x y
    rw [Matrix.sub_apply, zProduct, Matrix.mul_diagonal, Matrix.diagonal_mul, bond_entry]
    rw [hee]
    by_cases hy : y = flp i j x
    · rw [if_pos hy]
      subst hy
      have hd : ∏ k, (if k = b.left ∨ k = b.right then (1:ℂ) else
          if x k = flp i j x k then 1 else 0) = 1 := by
        apply Finset.prod_eq_one
        intro k _
        by_cases hk : k = i ∨ k = j
        · simp [i, j] at hk; simp [hk]
        · have : flp i j x k = x k := by simp [flp, hk]
          simp [this]
      rw [hd]
      have hi : flp i j x i = nb (x i) := by simp [flp]
      have hj : flp i j x j = nb (x j) := by simp [flp]
      simp only [i, j] at hi hj
      rw [hi, hj]
      simp only [hs]
      ring
    · rw [if_neg hy]
      by_cases hag : ∀ k, ¬ (k = i ∨ k = j) → x k = y k
      · by_cases hxy : y i = x i ∧ y j = x j
        · have : y = x := by
            funext k
            by_cases hk : k = i ∨ k = j
            · rcases hk with hk | hk
              · rw [hk]; exact hxy.1
              · rw [hk]; exact hxy.2
            · exact (hag k hk).symm
          subst this
          ring
        · have h2 : ¬ (y i = nb (x i) ∧ y j = nb (x j)) := by
            rintro ⟨h1, h2⟩
            apply hy
            funext k
            by_cases hk : k = i ∨ k = j
            · rcases hk with hk | hk
              · rw [hk]; simp [flp, h1]
              · rw [hk]; simp [flp, h2]
            · simp [flp, hk, hag k hk]
          rw [h4_zero b _ _ _ _ hxy h2]
          ring
      · push Not at hag
        obtain ⟨k, hk, hxk⟩ := hag
        have hk' : ¬ (k = b.left ∨ k = b.right) := not_or.mpr hk
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk', hxk])]
        ring

section generic2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem comm_prod {α : Type*} (l : List α) (f : α → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ)
    (a c : α → ℝ) (ha : ∀ x ∈ l, 0 ≤ a x) (hf : ∀ x ∈ l, ‖f x‖ ≤ Real.exp (a x))
    (hc : ∀ x ∈ l, ‖f x * Z - Z * f x‖ ≤ c x) :
    ‖(l.map f).prod‖ ≤ Real.exp (l.map a).sum ∧
    ‖(l.map f).prod * Z - Z * (l.map f).prod‖ ≤ Real.exp (l.map a).sum * (l.map c).sum := by
  induction l with
  | nil => simp [norm_one_le']
  | cons x l ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
      (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hax := ha x List.mem_cons_self
    have hfx := hf x List.mem_cons_self
    have hcx := hc x List.mem_cons_self
    set P := (l.map f).prod
    set σ := (l.map a).sum
    set τ := (l.map c).sum
    have hc0 : 0 ≤ c x := (norm_nonneg _).trans hcx
    have hes := Real.exp_pos σ
    have hτ : 0 ≤ τ := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg hes hneg
      linarith [(norm_nonneg _).trans ih2]
    have hea := Real.one_le_exp hax
    constructor
    · calc ‖f x * P‖ ≤ ‖f x‖ * ‖P‖ := norm_mul_le _ _
        _ ≤ Real.exp (a x) * Real.exp σ := mul_le_mul hfx ih1 (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (a x + σ) := (Real.exp_add _ _).symm
    · calc ‖f x * P * Z - Z * (f x * P)‖ = ‖f x * (P * Z - Z * P) + (f x * Z - Z * f x) * P‖ := by
            congr 1; noncomm_ring
        _ ≤ ‖f x‖ * ‖P * Z - Z * P‖ + ‖f x * Z - Z * f x‖ * ‖P‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ Real.exp (a x) * (Real.exp σ * τ) + c x * Real.exp σ :=
            add_le_add (mul_le_mul hfx ih2 (norm_nonneg _) (Real.exp_pos _).le)
              (mul_le_mul hcx ih1 (norm_nonneg _) hc0)
        _ ≤ Real.exp (a x + σ) * (c x + τ) := by
            rw [Real.exp_add]
            have h1 : c x * Real.exp σ ≤ c x * (Real.exp (a x) * Real.exp σ) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hc0
            nlinarith

theorem exp_comm (A Z : Matrix ι ι ℂ) (hZ : ‖Z‖ ≤ 1) :
    ‖mexp A * Z - Z * mexp A‖ ≤ ‖A * Z - Z * A‖ + 2 * (Real.exp ‖A‖ - 1 - ‖A‖) := by
  have hR := exp_rem A
  set R := mexp A - 1 - A
  calc ‖mexp A * Z - Z * mexp A‖ = ‖(A * Z - Z * A) + (R * Z - Z * R)‖ := by
        congr 1; simp only [R]; noncomm_ring
    _ ≤ ‖A * Z - Z * A‖ + (‖R‖ * ‖Z‖ + ‖Z‖ * ‖R‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans
          (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))))
    _ ≤ ‖A * Z - Z * A‖ + 2 * (Real.exp ‖A‖ - 1 - ‖A‖) := by
        have h0 := norm_nonneg R
        have : ‖R‖ * ‖Z‖ + ‖Z‖ * ‖R‖ ≤ 2 * ‖R‖ := by nlinarith [norm_nonneg Z]
        linarith

end generic2

theorem sum_aux {α : Type*} (l : List α) (w a : α → ℝ) (k : ℝ) (ha : ∀ x, 0 ≤ a x) :
    (l.map (fun x => k * w x + 2 * a x ^ 2)).sum ≤ k * (l.map w).sum + 2 * (l.map a).sum ^ 2 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h0 : 0 ≤ (l.map a).sum :=
      List.sum_nonneg (fun y hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact ha z)
    have := ha x
    nlinarith

end OSAux

open OSAux in
theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (S : Finset (Fin n)) (hS : S.Nonempty) (ε : ℝ) (hεpos : 0 < ε)
    (hε : ε * gamma B h ≤ 1/2) :
    ‖trotterStep B h ε - mexp ((-ε : ℂ) • fieldHamiltonian B h)‖ ≤
      2 * ε^2 * (gamma B h)^2 ∧
    ‖conjugatedZ B ε S - zProduct S‖ ≤ 5 * ε * weight B := by
  set F := fieldSum n with hF
  set H := fieldHamiltonian B h with hH
  set Γ := gamma B h with hΓ
  obtain ⟨hHherm, hrest⟩ := field_basic B h
  obtain ⟨hW, hHn⟩ := hrest hLY
  have hHnorm := hHn hh.le
  have hWnn : 0 ≤ weight B := hW
  have hΓnn : 0 ≤ Γ := by rw [hΓ, gamma]; positivity
  have hFn := F_norm n
  set a : ℂ := (ε * h : ℂ) with ha
  have ha_norm : ‖a‖ = ε * h := by
    rw [ha]
    have : ((ε : ℂ) * h) = ((ε * h : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set c0 : ℂ := (-ε / 2 : ℂ) with hc0
  have hc0n : ‖c0‖ = ε / 2 := by
    rw [hc0]
    have : (-(ε : ℂ) / 2) = ((-ε / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  set g0 : Bond n → QOp n := fun b => c0 • bondHamiltonian b with hg0
  set f : Bond n → QOp n := fun b => mexp (g0 b) with hf
  have hfH : ∀ b, (f b)ᴴ = f b := by
    intro b
    have : g0 b = ((-ε / 2 : ℝ) : ℂ) • bondHamiltonian b := by
      simp only [hg0, hc0]; push_cast; ring_nf
    simp only [hf]; rw [this]
    exact exp_herm _ _ (bond_basic b).1
  set L := layerL B ε with hL
  have hLf : L = (B.map f).prod := by
    rw [hL, layerL]
  have hLH : Lᴴ = (B.reverse.map f).prod := by
    rw [hLf, Matrix.conjTranspose_list_prod, List.map_map, List.map_reverse]
    congr 2
    exact List.map_congr_left (fun b _ => hfH b)
  have hA := bond_norm_sum ε hεpos c0 hc0n B hLY
  have h3w : 3 * (ε * weight B) ≤ 1 / 2 := by
    have : ε * Γ = 3 * (ε * weight B) + ε * (n * h) := by rw [hΓ, gamma]; ring
    have : 0 ≤ ε * (n * h) := by positivity
    linarith
  constructor
  · -- Trotter error
    set BsS : List (QOp n) := B.map g0 ++ [a • F] ++ B.reverse.map g0 with hBsS
    have hSprod : trotterStep B h ε = (BsS.map mexp).prod := by
      rw [trotterStep, ← hL, hLH, hLf]
      simp only [hBsS, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, Matrix.mul_one, List.map_map]
      simp only [Matrix.mul_assoc]
      rfl
    have hsumS : BsS.sum = (-ε : ℂ) • H := by
      simp only [hBsS, List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.map_reverse,
        List.sum_reverse]
      rw [show (B.map g0) = B.map (fun b => c0 • bondHamiltonian b) from rfl, ham_sum, hH,
        fieldHamiltonian, ha, hc0]
      module
    have hnormS : (BsS.map (fun B => ‖B‖)).sum ≤ ε * Γ := by
      simp only [hBsS, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.map_reverse, List.sum_reverse, List.map_map]
      have h2 : ‖a • F‖ ≤ ε * h * n := by
        rw [norm_smul, ha_norm]; exact mul_le_mul_of_nonneg_left hFn (by positivity)
      have h3 : (B.map ((fun B => ‖B‖) ∘ g0)).sum =
          (B.map (fun b => ‖c0 • bondHamiltonian b‖)).sum := rfl
      rw [h3, hΓ, gamma]
      nlinarith
    set BsT : List (QOp n) := [(-ε : ℂ) • H] with hBsT
    have hTprod : mexp ((-ε : ℂ) • H) = (BsT.map mexp).prod := by simp [hBsT]
    have hnormT : (BsT.map (fun B => ‖B‖)).sum ≤ ε * Γ := by
      simp only [hBsT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [norm_smul]
      have : ‖(-ε : ℂ)‖ = ε := by
        rw [show (-(ε : ℂ)) = ((-ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hHnorm hεpos.le
    have hsumT : BsT.sum = (-ε : ℂ) • H := by simp [hBsT]
    have hεΓ0 : 0 ≤ ε * Γ := by positivity
    obtain ⟨hS1, -⟩ := prod_exp_lin BsS
    obtain ⟨hT1, -⟩ := prod_exp_lin BsT
    rw [← hSprod, hsumS] at hS1
    rw [← hTprod, hsumT] at hT1
    have hσS0 : 0 ≤ (BsS.map (fun B => ‖B‖)).sum :=
      List.sum_nonneg (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
    have hσT0 : 0 ≤ (BsT.map (fun B => ‖B‖)).sum :=
      List.sum_nonneg (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
    have eS := Eg_mono hσS0 hnormS
    have eT := Eg_mono hσT0 hnormT
    have esq := Eg_sq hεΓ0 (by linarith)
    calc ‖trotterStep B h ε - mexp ((-ε : ℂ) • H)‖
        = ‖(trotterStep B h ε - 1 - (-ε : ℂ) • H) - (mexp ((-ε : ℂ) • H) - 1 - (-ε : ℂ) • H)‖ := by
          congr 1; abel
      _ ≤ ‖trotterStep B h ε - 1 - (-ε : ℂ) • H‖ + ‖mexp ((-ε : ℂ) • H) - 1 - (-ε : ℂ) • H‖ :=
          norm_sub_le _ _
      _ ≤ 2 * (ε * Γ) ^ 2 := by linarith
      _ = 2 * ε ^ 2 * Γ ^ 2 := by ring
  · -- conjugated Z
    set Zs := zProduct S with hZs
    have hZn : ‖Zs‖ ≤ 1 := by
      rw [hZs, zProduct, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun x => ?_)
      rw [norm_prod]
      apply le_of_eq
      apply Finset.prod_eq_one
      intro k _
      split_ifs <;> simp
    set w := ε * weight B with hw
    have hw0 : 0 ≤ w := by positivity
    set A := (B.map (fun b => ‖g0 b‖)).sum with hAdef
    have hA0 : 0 ≤ A :=
      List.sum_nonneg (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
    have hAw : A ≤ 3 / 2 * w := by
      have : A = (B.map (fun b => ‖c0 • bondHamiltonian b‖)).sum := rfl
      rw [this]; rw [hw]; linarith
    have hwzW : ∀ b ∈ B, b.wz ≤ weight B := by
      intro b hb
      unfold weight
      refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem hb)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ((bond_basic y).2 (hLY y hy)).1
    have hg0n : ∀ b ∈ B, ‖g0 b‖ ≤ ε / 2 * (3 * b.wz) := by
      intro b hb
      simp only [hg0]
      rw [norm_smul, hc0n]
      exact mul_le_mul_of_nonneg_left ((bond_basic b).2 (hLY b hb)).2 (by linarith)
    have hcomm : ∀ b ∈ B, ‖f b * Zs - Zs * f b‖ ≤ 2 * ε * b.wz + 2 * ‖g0 b‖ ^ 2 := by
      intro b hb
      have h1 := exp_comm (g0 b) Zs hZn
      have h2 : ‖g0 b * Zs - Zs * g0 b‖ ≤ 2 * ε * b.wz := by
        have : g0 b * Zs - Zs * g0 b = c0 • (bondHamiltonian b * Zs - Zs * bondHamiltonian b) := by
          simp only [hg0, smul_mul_assoc, mul_smul_comm, smul_sub]
        rw [this, norm_smul, hc0n]
        have := comm_bond b (hLY b hb) S
        rw [← hZs] at this
        nlinarith
      have h3 : ‖g0 b‖ ≤ 1 := by
        have := hg0n b hb
        have := hwzW b hb
        have := ((bond_basic b).2 (hLY b hb)).1
        nlinarith
      have h4 := Eg_sq (norm_nonneg (g0 b)) h3
      simp only [hf]
      linarith
    obtain ⟨-, hLZ⟩ := comm_prod B f Zs (fun b => ‖g0 b‖) (fun b => 2 * ε * b.wz + 2 * ‖g0 b‖ ^ 2)
      (fun b _ => norm_nonneg _) (fun b _ => norm_exp_le' _) hcomm
    rw [← hLf] at hLZ
    have hsum := sum_aux B (fun b => b.wz) (fun b => ‖g0 b‖) (2 * ε) (fun b => norm_nonneg _)
    have hsum' : (B.map (fun b => 2 * ε * b.wz + 2 * ‖g0 b‖ ^ 2)).sum ≤ 2 * w + 2 * A ^ 2 := by
      have e1 : (B.map (fun b => b.wz)).sum = weight B := rfl
      rw [e1] at hsum
      rw [hw]; linarith
    set Linv := (B.reverse.map (fun b => mexp (-(g0 b)))).prod with hLinvdef
    have hLinvL : Linv * L = 1 := by
      rw [hLf]; exact rev_prod_inv B f (fun b => mexp (-(g0 b))) (fun b => exp_inv (g0 b))
    have hLLinv : L * Linv = 1 := mul_eq_one_comm.mp hLinvL
    have hinv : L⁻¹ = Linv := Matrix.inv_eq_left_inv hLinvL
    have hLinvn : ‖Linv‖ ≤ Real.exp A := by
      have hlist : Linv = ((B.reverse.map (fun b => -(g0 b))).map mexp).prod := by
        rw [hLinvdef, List.map_map]; rfl
      rw [hlist]
      refine (prod_exp_lin _).2.trans (le_of_eq ?_)
      congr 1
      simp only [List.map_map, List.map_reverse, List.sum_reverse, Function.comp_def, norm_neg]
      exact hAdef.symm
    have hdiff : conjugatedZ B ε S - Zs = (L * Zs - Zs * L) * Linv := by
      rw [conjugatedZ, ← hL, ← hZs, hinv, Matrix.sub_mul, Matrix.mul_assoc Zs, hLLinv,
        Matrix.mul_one]
    have hE : Real.exp A * Real.exp A ≤ 1 + 3 * w + 9 * w ^ 2 := by
      rw [← Real.exp_add]
      have e1 := Eg_sq (x := 3 * w) (by positivity) (by linarith)
      have e2 := Real.exp_le_exp.mpr (show A + A ≤ 3 * w by linarith)
      nlinarith
    have hQ : 2 * w + 2 * A ^ 2 ≤ 2 * w + 9 / 2 * w ^ 2 := by nlinarith
    have hexpA := Real.exp_pos A
    rw [hdiff]
    calc ‖(L * Zs - Zs * L) * Linv‖ ≤ ‖L * Zs - Zs * L‖ * ‖Linv‖ := norm_mul_le _ _
      _ ≤ (Real.exp A * (2 * w + 2 * A ^ 2)) * Real.exp A := by
          refine mul_le_mul (hLZ.trans ?_) hLinvn (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hsum' hexpA.le
      _ = (Real.exp A * Real.exp A) * (2 * w + 2 * A ^ 2) := by ring
      _ ≤ (1 + 3 * w + 9 * w ^ 2) * (2 * w + 9 / 2 * w ^ 2) :=
          mul_le_mul hE hQ (by positivity) (by positivity)
      _ ≤ 5 * w := by
          have hw6 : w ≤ 1 / 6 := by linarith
          have hww : w * w ≤ w * (1 / 6) := mul_le_mul_of_nonneg_left hw6 hw0
          have hp : 1 + 3 * w + 9 * w ^ 2 ≤ 7 / 4 := by rw [sq]; linarith
          have hq : 2 + 9 / 2 * w ≤ 11 / 4 := by linarith
          have hq0 : 0 ≤ 2 + 9 / 2 * w := by linarith
          have hpq : (1 + 3 * w + 9 * w ^ 2) * (2 + 9 / 2 * w) ≤ 7 / 4 * (11 / 4) :=
            mul_le_mul hp hq hq0 (by norm_num)
          have hrw : (1 + 3 * w + 9 * w ^ 2) * (2 * w + 9 / 2 * w ^ 2) =
              w * ((1 + 3 * w + 9 * w ^ 2) * (2 + 9 / 2 * w)) := by ring
          rw [hrw]
          have := mul_le_mul_of_nonneg_left hpq hw0
          linarith
      _ = 5 * ε * weight B := by rw [hw]; ring

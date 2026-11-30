-- Prove2me | solution 1 for CxH24.transport_first
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T16:00:10.209041+00:00
-- url     : https://prove2.me/submissions/c2b299ef-122e-4500-8d86-ae8d0050994b

import Definitions.hex_1b.hex_f0.Def_IntMul_Kappa_R8_AlternatingTransport
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


namespace CxGaussScalar
open Complex

/-- A Gaussian integer of norm 2^r becomes a fourth root after multiplication
by ((1-i)/2)^r. This handles odd lines and alternating planes uniformly. -/
theorem normalize (r : ℕ) (a b : ℤ) (hn : a ^ 2 + b ^ 2 = (2 : ℤ) ^ r) :
    (((a : ℂ) + (b : ℂ) * I) * ((1 - I) / 2) ^ r) ^ 4 = 1 := by
  induction r generalizing a b with
  | zero =>
    rw [pow_zero] at hn
    have aa : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a-1), sq_nonneg (a+1)]
    have bb : -1 ≤ b ∧ b ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b-1), sq_nonneg (b+1)]
    obtain ⟨al, au⟩ := aa
    obtain ⟨bl, bu⟩ := bb
    interval_cases a <;> interval_cases b <;> norm_num [I_pow_four] at * <;>
      linear_combination I_pow_four
  | succ r ih =>
    have sqmod (x : ℤ) : x ^ 2 % 2 = x % 2 := by
      rw [pow_two, Int.mul_emod]
      rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx | hx <;> rw [hx] <;> decide
    have ev : (a ^ 2 + b ^ 2) % 2 = 0 := by rw [hn, pow_succ]; simp
    rw [Int.add_emod, sqmod, sqmod] at ev
    let p := (a + b) / 2
    let k := (b - a) / 2
    have ha : a = p - k := by dsimp [p, k]; omega
    have hb : b = p + k := by dsimp [p, k]; omega
    have hnorm : (p - k) ^ 2 + (p + k) ^ 2 = 2 ^ r * 2 := by
      rw [← ha, ← hb, hn, pow_succ]
    have step : ((a : ℂ) + (b : ℂ) * I) * ((1 - I) / 2) = (p : ℂ) + (k : ℂ) * I := by
      have hac : (a : ℂ) = p - k := by exact_mod_cast ha
      have hbc : (b : ℂ) = p + k := by exact_mod_cast hb
      rw [hac, hbc]
      linear_combination -((p : ℂ) + (k : ℂ)) / 2 * I_sq
    rw [pow_succ' ((1 - I) / 2 : ℂ) r, ← mul_assoc, step]
    exact ih p k (by nlinarith [hnorm])

/-- Every finite sum of fourth roots has integral real and imaginary coordinates. -/
theorem sum_coords {A : Type*} (s : Finset A) (q : A → ℂ) (quartic : ∀ a ∈ s, q a ^ 4 = 1) :
    ∃ a b : ℤ, (∑ x ∈ s, q x) = (a : ℂ) + (b : ℂ) * I := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨a, b, hab⟩ := ih (fun t ht => quartic t (Finset.mem_insert_of_mem ht))
    have hq := quartic x (Finset.mem_insert_self x s)
    have hprod : (q x - 1) * (q x + 1) * (q x - I) * (q x + I) = 0 := by
      calc _ = (q x ^ 2 - 1) * (q x ^ 2 - I ^ 2) := by ring
           _ = 0 := by rw [I_sq]; linear_combination hq
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hprod
    rw [Finset.sum_insert hx, hab]
    rcases hprod with ((h | h) | h) | h
    · exact ⟨a+1, b, by rw [h]; push_cast; ring⟩
    · exact ⟨a-1, b, by rw [h]; push_cast; ring⟩
    · exact ⟨a, b+1, by rw [h]; push_cast; ring⟩
    · exact ⟨a, b-1, by rw [h]; push_cast; ring⟩

end CxGaussScalar


namespace CxGaussKernel
open Complex
open scoped ComplexConjugate

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The character associated to a binary quadratic phase. The nondegeneracy
witness finds a point with sign -1 against every nonzero translation. -/
structure Phase (A : Type*) [AddCommGroup A] where
  q : A → ℂ
  character : A → A → ℂ
  zero : q 0 = 1
  quartic : ∀ x, q x ^ 4 = 1
  twist : ∀ x y, q (x + y) = q x * q y * character x y
  sign_sq : ∀ x y, character x y * character x y = 1
  right_zero : ∀ x, character x 0 = 1
  left_add : ∀ x y t, character (x + y) t = character x t * character y t
  nondeg : ∀ t ≠ 0, ∃ y, character y t = -1

variable (P : Phase A)

omit [Fintype A] in
private theorem q_ne (t : A) : P.q t ≠ 0 := by
  intro h
  simpa [h] using P.quartic t

omit [Fintype A] in
private theorem q_unit (t : A) : P.q t * conj (P.q t) = 1 := by
  rw [Complex.mul_conj]
  have h := congrArg Complex.normSq (P.quartic t)
  simp only [map_pow, map_one] at h
  have hp := Complex.normSq_nonneg (P.q t)
  have h1 : Complex.normSq (P.q t) = 1 := by nlinarith [sq_nonneg (Complex.normSq (P.q t) ^ 2 - 1), sq_nonneg (Complex.normSq (P.q t)-1)]
  simp [h1]

/-- Completing the square uses translation of the whole finite sum. -/
theorem complete_square (t : A) :
    (∑ z, P.q z * P.character z t) = (∑ z, P.q z) / P.q t := by
  apply (eq_div_iff (q_ne P t)).2
  rw [Finset.sum_mul]
  calc _ = ∑ z, P.q (z + t) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [P.twist]
        ring
       _ = ∑ z, P.q z := Equiv.sum_comp (Equiv.addRight t) P.q

/-- The quadratic kernel factors into two inverse diagonal phases around
the binary Walsh sign, multiplied by its Gauss sum. -/
theorem kernel_factor (x y : A) :
    (∑ z, P.q z * P.character z (x + y)) =
      (∑ z, P.q z) / P.q x * P.character x y / P.q y := by
  rw [complete_square, P.twist]
  have hb : P.character x y ≠ 0 := by
    intro h
    simpa [h] using P.sign_sq x y
  field_simp [q_ne P x, q_ne P y, hb]
  linear_combination -(∑ z, P.q z) * P.sign_sq x y

theorem sum_character (t : A) (ht : t ≠ 0) : (∑ z, P.character z t) = 0 := by
  obtain ⟨y, hy⟩ := P.nondeg t ht
  have h : (∑ z, P.character (z + y) t) = ∑ z, P.character z t :=
    Equiv.sum_comp (Equiv.addRight y) (fun z => P.character z t)
  simp only [P.left_add, hy, mul_neg_one, Finset.sum_neg_distrib] at h
  linear_combination -h / 2

theorem gauss_norm : (∑ z, P.q z) * conj (∑ z, P.q z) = (Fintype.card A : ℂ) := by
  classical
  rw [map_sum, Finset.mul_sum]
  calc
    _ = ∑ y, ∑ t, P.q (t + y) * conj (P.q y) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.sum_mul]
        congr 1
        exact (Equiv.sum_comp (Equiv.addRight y) P.q).symm
    _ = ∑ t, ∑ y, P.q t * P.character y t := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro y _
        rw [add_comm t y, P.twist]
        calc _ = P.q t * P.character y t * (P.q y * conj (P.q y)) := by ring
             _ = _ := by rw [q_unit, mul_one]
    _ = ∑ t : A, if t = 0 then (Fintype.card A : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t = 0
        · subst t
          simp [P.zero, P.right_zero]
        · rw [← Finset.mul_sum, sum_character P t ht]
          simp [ht]
    _ = _ := by simp

/-- For every nondegenerate binary phase in rank r the scalar in the normalized
Walsh factorization is a fourth root, including alternating and mixed-sign cases. -/
theorem gauss_fourth (r : ℕ) (size : Fintype.card A = 2 ^ r) :
    ((∑ z, P.q z) * ((1 - I) / 2) ^ r) ^ 4 = 1 := by
  obtain ⟨a, b, hab⟩ := CxGaussScalar.sum_coords Finset.univ P.q (fun t _ => P.quartic t)
  have h := congrArg Complex.re (gauss_norm P)
  rw [Complex.mul_conj, hab] at h
  simp [Complex.normSq_apply, size] at h
  have h2re : ((2 : ℂ) ^ r).re = (2 : ℝ) ^ r := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h2re] at h
  rw [hab]
  apply CxGaussScalar.normalize
  exact_mod_cast (show (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (2 : ℝ) ^ r by nlinarith [h])

end CxGaussKernel


namespace CxGaussSigned
open Complex CxGaussKernel


private lemma bit_cases (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide

/-- The character of one binary bit and the signed phase of one occupied coordinate. -/

private lemma two_bit : (2 : Bit) = 0 := by decide

private theorem sign_add (x y : Bit) : sign (x+y) = sign x * sign y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> norm_num [sign, two_bit]
  exact two_bit

private theorem phase_bit_add (neg : Bool) (x y : Bit) :
    phaseBit neg (x+y) = phaseBit neg x * phaseBit neg y * sign (x*y) := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    cases neg <;> norm_num [phaseBit, sign, I_mul_I, two_bit]
  all_goals intro h; exact False.elim (h two_bit)

private theorem sign_sum {ι : Type*} (s : Finset ι) (g : ι → Bit) :
    sign (∑ i ∈ s, g i) = ∏ i ∈ s, sign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, sign_add, ih]

variable {r n : ℕ}

/-- Nondegeneracy of the pulled-back dot product is the only Gram-matrix assumption. -/
def nonsingular (L : Vector r →ₗ[Bit] Vector n) : Prop :=
  ∀ t, (∀ y, gram L y t = 0) → t = 0

def signed (L : Vector r →ₗ[Bit] Vector n) (neg : Fin n → Bool) (nd : nonsingular L) :
    Phase (Vector r) where
  q := weightPhase L neg
  character y t := sign (gram L y t)
  zero := by simp [weightPhase, phaseBit]
  quartic x := by
    unfold weightPhase
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro i _
    rcases bit_cases (L x i) with h | h <;> cases hi : neg i <;> simp [phaseBit, h, I_pow_four]
    linear_combination I_pow_four
  twist x y := by
    simp only [weightPhase, map_add, Pi.add_apply, phase_bit_add, gram, sign_sum, Finset.prod_mul_distrib]
  sign_sq x y := by
    rcases bit_cases (gram L x y) with h | h <;> simp [sign, h]
  right_zero x := by simp [gram, sign]
  left_add x y t := by simp [gram, add_mul, Finset.sum_add_distrib, sign_add]
  nondeg t ht := by
    classical
    by_contra! h
    apply ht (nd t fun y => ?_)
    rcases bit_cases (gram L y t) with hj | hj
    · exact hj
    · exact False.elim ((h y) (by simp [sign, hj]))

/-- The upstream square-completion identity and its scalar condition, for
every rank and arbitrary positive/negative coordinate signs. -/
theorem normal_form (L : Vector r →ₗ[Bit] Vector n) (neg : Fin n → Bool) (nd : nonsingular L) :
    let Q := weightPhase L neg
    (∀ x y, (∑ z, Q z * sign (gram L z (x+y))) =
      (∑ z, Q z) / Q x * sign (gram L x y) / Q y) ∧
    ((∑ z, Q z) * ((1-I)/2)^r)^4 = 1 := by
  exact ⟨kernel_factor (signed L neg nd), gauss_fourth (signed L neg nd) r (by simp [Vector, Bit])⟩

/-- The rank-two alternating example with ambient columns 011 and 110. -/
def plane : Vector 2 →ₗ[Bit] Vector 3 where
  toFun x := ![x 0, x 0 + x 1, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_assoc, add_comm, add_left_comm]
  map_smul' a x := by ext i; fin_cases i <;> simp [mul_add]

theorem plane_alternating : ∀ x, gram plane x x = 0 := by decide +kernel

theorem plane_nonsingular : nonsingular plane := by
  unfold nonsingular
  decide +kernel

/-- A nonzero alternating plane has the same scalar guarantee for all eight sign choices. -/
theorem plane_scalar (neg : Fin 3 → Bool) :
    ((∑ z, weightPhase plane neg z) * ((1-I)/2)^2)^4 = 1 :=
  (normal_form plane neg plane_nonsingular).2

end CxGaussSigned


namespace CxPhaseWrap
open Matrix Complex Butterfly P8Lift IntMul.Kappa.R6.Cx

set_option linter.unusedSectionVars false

variable {R : Type} [Fintype R] [DecidableEq R] {m : ℕ} {κ : Type}
variable [Fintype κ] [DecidableEq κ]


theorem no_children (w : R) (j : Fin m) (a : ℕ) (is : List (Other j)) :
    (program w j a is).filterMap HStep.width = [] := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (program w j a is ++ [HStep.rowAdd w i.val j i.property]).filterMap HStep.width = []
    rw [List.filterMap_append, ih]
    rfl

theorem length (w : R) (j : Fin m) (a : ℕ) (is : List (Other j)) :
    (program w j a is).length = 2 * is.length + 1 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [program, ih]; omega

def parity (j : Fin m) (is : List (Other j)) (x : Addr m κ) (c : κ) : Fin 2 :=
  x (j,c) + (is.map (fun i => x (i.val,c))).sum

private theorem parity_cons (j : Fin m) (i : Other j) (is : List (Other j)) (x : Addr m κ) (c : κ) :
    parity j is (rowAddr i.val j x) c = parity j (i :: is) x c := by
  have h : is.map (fun t => rowAddr i.val j x (t.val,c)) = is.map (fun t => x (t.val,c)) := by
    apply List.map_congr_left
    intro t _
    simp [rowAddr, t.property]
  unfold parity
  rw [h]
  simp [rowAddr, add_assoc]

private def shift (w : R) (i j : Fin m) (p : R × Addr m κ) : R × Addr m κ :=
  if p.1 = w then (p.1, rowAddr i j p.2) else p

private theorem shift_twice (w : R) (i j : Fin m) (hij : i ≠ j) (p : R × Addr m κ) :
    shift w i j (shift w i j p) = p := by
  obtain ⟨r,x⟩ := p
  by_cases h : r = w <;> simp [shift, h, rowAddr_invol hij]

private theorem row_entry (ch : Finset (Fin m) → Op (Fin m × κ)) (w : R) (i j : Fin m)
    (hij : i ≠ j) (p q : R × Addr m κ) :
    (HStep.rowAdd w i j hij).den ch p q = if q = shift w i j p then 1 else 0 := by
  obtain ⟨r,x⟩ := p
  obtain ⟨s,y⟩ := q
  by_cases h : r = s
  · subst s
    by_cases hw : r = w <;> simp [HStep.den, RStep.den, shift, hw, eq_comm]
  · have hsr := Ne.symm h
    by_cases hw : r = w
    · subst r
      simp [HStep.den, RStep.den, shift, h, hsr]
    · simp [HStep.den, RStep.den, shift, h, hsr, hw]

private theorem row_diagonal_row (ch : Finset (Fin m) → Op (Fin m × κ)) (w : R)
    (i j : Fin m) (hij : i ≠ j) (d : R × Addr m κ → ℂ) :
    let u := (HStep.rowAdd w i j hij).den ch
    u * Matrix.diagonal d * u = Matrix.diagonal (fun p => d (shift w i j p)) := by
  ext p q
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, row_entry]
  calc
    _ = ∑ k, if k = shift w i j p then d k * (if q = shift w i j k then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = shift w i j p <;> simp [hk]
    _ = _ := by simp [shift_twice w i j hij, Matrix.diagonal_apply, eq_comm]

/-- Matrix denotation for all roles, all columns and all child oracles. -/
theorem den (ch : Finset (Fin m) → Op (Fin m × κ)) (w : R) (j : Fin m) (a : ℕ) (is : List (Other j)) :
    denListH ch (program w j a is) = Matrix.diagonal (fun p : R × Addr m κ =>
      if p.1 = w then I ^ (∑ c, a * (parity j is p.2 c).val) else 1) := by
  induction is with
  | nil =>
    rw [program, denListH_single]
    change Matrix.diagonal _ = Matrix.diagonal _
    congr 1
    funext p
    by_cases h : p.1 = w
    · simp [RStep.phExp, parity, h, Fintype.sum_prod_type, ite_mul]
      rw [Finset.sum_comm]
      simp
    · simp [h]
  | cons i is ih =>
    rw [program, denListH_cons, denListH_append, denListH_single, ih, row_diagonal_row]
    congr 1
    funext p
    by_cases h : p.1 = w <;> simp [shift, h, parity_cons]

end CxPhaseWrap


namespace CxAlternatingPlane
open Matrix Complex Butterfly P8Lift IntMul.Kappa.R6.Cx

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The per-column kernel has diagonal -1/2 and off-diagonal +1/2. -/
noncomputable def entry (a b c d : Fin 2) : ℂ := if a = c ∧ b = d then -1/2 else 1/2

/-- The four-term Walsh sum of (+1,-1,-1,-1), the weight phase on
the positive alternating plane with binary columns 011 and 110. -/
theorem four_term (a b c d : Fin 2) :
    let s : ℂ := if a = c then 1 else -1
    let t : ℂ := if b = d then 1 else -1
    (1 - s - t - s*t) / 4 = entry a b c d := by
  by_cases h : a = c <;> by_cases h' : b = d <;> norm_num [entry, h, h']

private theorem local_factor (a b c d : Fin 2) :
    I * I ^ (3 * (a+b).val) * (Butterfly.Cm a d * Butterfly.Cm b c) * I ^ (3 * (c+d).val) =
      entry a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [entry, Butterfly.Cm, Butterfly.Xm, Butterfly.ca, Butterfly.cb, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.val_add] <;> ring_nf <;> norm_num [I_sq, I_pow_four]


theorem widths : steps.filterMap HStep.width = [2] := by decide +kernel
theorem step_count : steps.length = 11 := by decide +kernel

private def exchanged (y : Addr 2 κ) := rowAddr 0 1 (rowAddr 1 0 (rowAddr 0 1 y))

omit [Fintype κ] [DecidableEq κ] in
private theorem exchanged_values (y : Addr 2 κ) (c : κ) :
    exchanged y (0,c) = y (1,c) ∧ exchanged y (1,c) = y (0,c) := by
  simp [exchanged, rowAddr]
  generalize y (0,c) = a
  generalize y (1,c) = b
  revert a b
  decide

private theorem right_row (ch : Finset (Fin 2) → Op (Fin 2 × κ))
    (A : ROp Unit 2 κ) (i j : Fin 2) (hij : i ≠ j) (x y : Addr 2 κ) :
    (A * (HStep.rowAdd () i j hij).den ch) ((),x) ((),y) = A ((),x) ((),rowAddr i j y) := by
  have eqv (z : Addr 2 κ) : y = rowAddr i j z ↔ z = rowAddr i j y := by
    constructor
    · intro h
      rw [h, rowAddr_invol hij]
    · intro h
      rw [h, rowAddr_invol hij]
  have row (k : Unit × Addr 2 κ) : (HStep.rowAdd () i j hij).den ch k ((),y) =
      if k = ((),rowAddr i j y) then 1 else 0 := by
    obtain ⟨u,z⟩ := k
    cases u
    simp [HStep.den, RStep.den, eqv]
  rw [Matrix.mul_apply]
  simp_rw [row, mul_ite, mul_one, mul_zero]
  simp

private theorem right_swap (ch : Finset (Fin 2) → Op (Fin 2 × κ))
    (A : ROp Unit 2 κ) (x y : Addr 2 κ) :
    (A * denListH ch swapSteps) ((),x) ((),y) = A ((),x) ((),exchanged y) := by
  simp only [swapSteps, denListH_cons, denListH_nil, one_mul, ← mul_assoc, right_row, exchanged]

private def phaseValue (x : Addr 2 κ) := I ^ (∑ c, 3 * (x (0,c) + x (1,c)).val)

private theorem den_parity (ch : Finset (Fin 2) → Op (Fin 2 × κ)) :
    denListH ch paritySteps = Matrix.diagonal fun p : Unit × Addr 2 κ => phaseValue p.2 := by
  rw [paritySteps, CxPhaseWrap.den]
  simp [phaseValue, CxPhaseWrap.parity]

private theorem den_scalar (ch : Finset (Fin 2) → Op (Fin 2 × κ)) :
    scalar.den ch = Matrix.diagonal (fun _ : Unit × Addr 2 κ => I ^ Fintype.card κ) := by
  simp [scalar, HStep.den, RStep.den, RStep.phExp]

private theorem den_middle (x y : Addr 2 κ) :
    middle.den chEx ((),x) ((),y) = ∏ c, Butterfly.Cm (x (0,c)) (y (0,c)) * Butterfly.Cm (x (1,c)) (y (1,c)) := by
  have emptyFam : setFam (κ := κ) (∅ : Finset (Fin 2)) Zm = fun _ => 1 := by funext p; simp [setFam]
  have fullFam : setFam (κ := κ) (Finset.univ : Finset (Fin 2)) Butterfly.Cm = fun _ => Butterfly.Cm := by funext p; simp [setFam]
  simp [middle, HStep.den, signedOp, chEx, emptyFam, fullFam, Butterfly.tensF_one, P8Lift.wireOp, P8Lift.blockOp, Butterfly.tensF, Fintype.prod_prod_type, Fin.prod_univ_two, Finset.prod_mul_distrib]

/-- Exact matrix denotation for all column types. Every column sees the
alternating-plane kernel, and the single recursive call has width two. -/
theorem exact_kernel (x y : Addr 2 κ) :
    denListH chEx steps ((),x) ((),y) = ∏ c, entry (x (0,c)) (x (1,c)) (y (0,c)) (y (1,c)) := by
  have fact : denListH (chEx (κ := κ)) steps =
      (((scalar.den chEx * denListH chEx paritySteps) * middle.den chEx) * denListH chEx swapSteps) *
        denListH chEx paritySteps := by
    simp [steps, denListH_append, denListH_cons, mul_assoc]
  rw [fact, den_parity, den_scalar, Matrix.mul_diagonal, right_swap, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul, den_middle]
  simp only [phaseValue, (exchanged_values y _).1, (exchanged_values y _).2]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  rw [show I ^ Fintype.card κ = ∏ _c : κ, I by simp]
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  exact local_factor _ _ _ _

end CxAlternatingPlane


namespace CxPlaneFourier
open Complex CxGaussSigned CxGaussKernel CxAlternatingPlane
open IntMul.Kappa.R6.Cx P8Lift Butterfly

abbrev pos (z : Vector 2) := weightPhase plane (fun _ => false) z

private theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by revert a; decide

private theorem vector_zero (z : Vector 2) : z = 0 ↔ z 0 = 0 ∧ z 1 = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨ha, hb⟩
    funext i
    fin_cases i <;> assumption

/-- The positive signed-weight phase on columns 011 and 110. -/
theorem phase_values (z : Vector 2) : pos z = if z = 0 then 1 else -1 := by
  rcases bit_cases (z 0) with ha | ha <;> rcases bit_cases (z 1) with hb | hb <;>
    norm_num [pos, weightPhase, plane, phaseBit, Fin.prod_univ_succ, ha, hb, vector_zero, I_mul_I, show (2 : Bit) = 0 by decide]
  change I * (1 * I) = -1
  simp [I_mul_I]

theorem gauss_sum : (∑ z : Vector 2, pos z) = -2 := by
  classical
  simp_rw [phase_values]
  rw [show (∑ z : Vector 2, if z = 0 then (1 : ℂ) else -1) =
    ∑ z : Vector 2, ((if z = 0 then 2 else 0) - 1 : ℂ) by
      apply Finset.sum_congr rfl
      intro z _
      split <;> norm_num]
  norm_num [Finset.sum_sub_distrib, CxGaussSigned.Vector, Bit]


private theorem sum_zero (a b c d : Fin 2) : coords a b + coords c d = 0 ↔ a = c ∧ b = d := by
  revert a b c d
  decide +kernel

noncomputable def kernel (u v : Vector 2) : ℂ :=
  (∑ z : Vector 2, pos z * sign (gram plane z (u+v))) / 4

/-- The normalized Fourier kernel of the published three-bit alternating
plane agrees entrywise with the positive two-row child program. -/
theorem kernel_entry (a b c d : Fin 2) : kernel (coords a b) (coords c d) = entry a b c d := by
  have complete := complete_square (signed plane (fun _ => false) plane_nonsingular)
    (coords a b + coords c d)
  change (∑ z : Vector 2, pos z * sign (gram plane z (coords a b + coords c d))) =
    (∑ z : Vector 2, pos z) / pos (coords a b + coords c d) at complete
  rw [kernel, complete, gauss_sum, phase_values]
  by_cases h : a = c ∧ b = d
  · rw [if_pos ((sum_zero a b c d).2 h), entry, if_pos h]
    norm_num
  · rw [if_neg (fun hz => h ((sum_zero a b c d).1 hz)), entry, if_neg h]
    norm_num

/-- Physical gate semantics equal the signed Hamming-weight Fourier kernel
on every column. This program has precisely one child of width two. -/
theorem exact_fourier {κ : Type} [Fintype κ] [DecidableEq κ] (x y : Addr 2 κ) :
    denListH chEx steps ((),x) ((),y) =
      ∏ c, kernel (coords (x (0,c)) (x (1,c))) (coords (y (0,c)) (y (1,c))) := by
  rw [exact_kernel]
  simp_rw [kernel_entry]

end CxPlaneFourier


namespace CxPlaneReuse
open Complex CxGaussSigned CxPlaneFourier CxAlternatingPlane
open IntMul.Kappa.R6.Cx P8Lift Butterfly


private theorem single_weight (a : Bit) : phaseBit false a = I ^ a.val := by
  have cases (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide
  rcases cases a with rfl | rfl <;> norm_num [phaseBit, Bit] <;>
    (change I = I ^ (1 : ℕ); simp)

theorem phase_of_weight {n : ℕ} (L : Vector 2 →ₗ[Bit] Vector n) (z : Vector 2) :
    weightPhase L (fun _ => false) z = I ^ (rawWeight L z % 4) := by
  unfold weightPhase rawWeight
  simp_rw [single_weight]
  rw [Finset.prod_pow_eq_pow_sum, I_pow_eq_pow_mod]


/-- A residual with the same mod-four weights and Gram pairing uses the same
two-row physical program in its basis coordinates. -/
theorem transport {n : ℕ} (L : Vector 2 →ₗ[Bit] Vector n)
    (weights : ∀ z, rawWeight L z % 4 = rawWeight plane z % 4)
    (pairing : ∀ z w, gram L z w = gram plane z w)
    {κ : Type} [Fintype κ] [DecidableEq κ] (x y : Addr 2 κ) :
    denListH chEx steps ((),x) ((),y) =
      ∏ c, modelKernel L (coords (x (0,c)) (x (1,c))) (coords (y (0,c)) (y (1,c))) := by
  rw [exact_fourier]
  apply Finset.prod_congr rfl
  intro c _
  unfold kernel modelKernel pos
  simp_rw [phase_of_weight, weights, pairing]

end CxPlaneReuse


namespace CxH24
open Complex CxGaussSigned CxGaussKernel CxPlaneFourier CxPlaneReuse CxAlternatingPlane
open IntMul.Kappa.R6.Cx P8Lift Butterfly Matrix

/-- Stage-one inject 124524, scratch slot 13891. -/
abbrev injectPlane := twoMasks 24 9 12
/-- Stage-one gate 112839, scratch slot 1862. -/

theorem inject_weights : ∀ z, rawWeight injectPlane z % 4 = rawWeight plane z % 4 := by decide +kernel
theorem inject_gram : ∀ z w, gram injectPlane z w = gram plane z w := by decide +kernel

/-- The original 11-step circuit compiles unchanged in basis coordinates for
the actual 24-point injection residual. -/
theorem inject_physical {κ : Type} [Fintype κ] [DecidableEq κ] (x y : Addr 2 κ) :
    denListH chEx steps ((),x) ((),y) =
      ∏ c, modelKernel injectPlane (coords (x (0,c)) (x (1,c))) (coords (y (0,c)) (y (1,c))) :=
  transport injectPlane inject_weights inject_gram x y

theorem first_weights : ∀ z, rawWeight firstPlane z % 4 = if z = coords 1 0 then 2 else 0 := by decide +kernel
theorem first_gram : ∀ z w, gram firstPlane z w = gram plane z w := by decide +kernel

private theorem first_nd : nonsingular firstPlane := by
  unfold nonsingular
  simp_rw [first_gram]
  exact plane_nonsingular

private theorem first_phase (z : Vector 2) :
    weightPhase firstPlane (fun _ => false) z = if z = coords 1 0 then -1 else 1 := by
  rw [phase_of_weight, first_weights]
  by_cases h : z = coords 1 0 <;> simp [h, I_sq]

private theorem first_sum : (∑ z : Vector 2, weightPhase firstPlane (fun _ => false) z) = 2 := by
  classical
  simp_rw [first_phase]
  rw [show (∑ z : Vector 2, if z = coords 1 0 then (-1 : ℂ) else 1) =
    ∑ z : Vector 2, (1 - (if z = coords 1 0 then 2 else 0) : ℂ) by
      apply Finset.sum_congr rfl
      intro z _
      split <;> norm_num]
  norm_num [Finset.sum_sub_distrib, CxGaussSigned.Vector, Bit]

private theorem shape (a b c d : Fin 2) :
    coords a b + coords c d = coords 1 0 ↔ a ≠ c ∧ b = d := by
  revert a b c d
  decide +kernel

private theorem kernel_at {n : ℕ} (L : CxGaussSigned.Vector 2 →ₗ[Bit] CxGaussSigned.Vector n) (nd : nonsingular L) (u v : CxGaussSigned.Vector 2) :
    modelKernel L u v = ((∑ z, weightPhase L (fun _ => false) z) / weightPhase L (fun _ => false) (u+v)) / 4 := by
  exact congrArg (fun k : ℂ => k / 4) (complete_square (signed L (fun _ => false) nd) (u+v))

theorem first_entry (a b c d : Fin 2) :
    modelKernel firstPlane (coords a b) (coords c d) =
      (if b = d then -1 else 1) * entry a b c d := by
  rw [kernel_at firstPlane first_nd, first_sum, first_phase]
  by_cases ha : a = c <;> by_cases hb : b = d <;> simp [shape, entry, ha, hb] <;> norm_num


theorem first_widths : firstSteps.filterMap HStep.width = [2] := by decide +kernel
theorem first_length : firstSteps.length = 13 := by decide +kernel

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem char_den (k : ℕ) (ch : Finset (Fin 2) → Op (Fin 2 × κ)) :
    (charStep k).den ch = diagonal fun q : Unit × Addr 2 κ => ∏ c, I ^ (k + 2*(q.2 (1,c)).val) := by
  simp only [charStep, HStep.den, RStep.den]
  congr 1
  funext p
  simp [RStep.phExp, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.prod_pow_eq_pow_sum,
    Finset.sum_add_distrib, Nat.mul_comm]

private theorem factor (b d : Fin 2) :
    I ^ (2 + 2*b.val) * I ^ (0 + 2*d.val) = (if b = d then -1 else 1 : ℂ) := by
  fin_cases b <;> fin_cases d <;> norm_num [I_sq, I_pow_four]

/-- Two local phase operations extend the same child to the first actual
alternating change, whose three nonzero weights are 2,0,0 modulo four. -/
theorem first_physical (x y : Addr 2 κ) :
    denListH chEx firstSteps ((),x) ((),y) =
      ∏ c, modelKernel firstPlane (coords (x (0,c)) (x (1,c))) (coords (y (0,c)) (y (1,c))) := by
  rw [firstSteps, denListH_append, denListH_append, denListH_single, denListH_single,
    char_den, char_den, Matrix.diagonal_mul, Matrix.mul_diagonal, exact_kernel]
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  rw [first_entry, ← factor]
  ring

/-- Reuse the 13-step unmodified program after certifying the phase and
pairing in the chosen basis of another positive residual. -/
theorem checked_transport_first {n : ℕ} (L : CxGaussSigned.Vector 2 →ₗ[Bit] CxGaussSigned.Vector n)
    (weights : ∀ z, rawWeight L z % 4 = rawWeight firstPlane z % 4)
    (pairing : ∀ z w, gram L z w = gram firstPlane z w) (x y : Addr 2 κ) :
    denListH chEx firstSteps ((),x) ((),y) =
      ∏ c, modelKernel L (coords (x (0,c)) (x (1,c))) (coords (y (0,c)) (y (1,c))) := by
  rw [first_physical]
  apply Finset.prod_congr rfl
  intro c _
  unfold modelKernel
  simp_rw [phase_of_weight, weights, pairing]

end CxH24

open Complex CxGaussSigned CxPlaneFourier CxPlaneReuse CxAlternatingPlane CxH24
open IntMul.Kappa.R6.Cx P8Lift Butterfly Matrix

theorem solution {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (L : CxGaussSigned.Vector 2 →ₗ[Bit] CxGaussSigned.Vector n)
    (weights : ∀ z, rawWeight L z % 4 = rawWeight firstPlane z % 4)
    (pairing : ∀ z w, gram L z w = gram firstPlane z w) (x y : Addr 2 κ) :
    denListH chEx firstSteps ((),x) ((),y) =
      ∏ c, modelKernel L (coords (x (0,c)) (x (1,c))) (coords (y (0,c)) (y (1,c))) := by
  exact CxH24.checked_transport_first L weights pairing x y

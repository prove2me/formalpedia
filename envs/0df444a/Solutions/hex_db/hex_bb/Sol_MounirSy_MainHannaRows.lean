-- Prove2me | solution 1 for MounirSy.MainHannaRows
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:30:19.044478+00:00
-- url     : https://prove2.me/submissions/485b75d9-bbcd-4267-b751-16e3822ba74b

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/006-hanna-rows/HannaRows.lean
import Definitions.hex_a2.hex_3b.Def_MounirSy_HannaRows
/-!
# Uniform recurrences for Hanna's array (A137634) and the row A137637
Mounir Sy

Binomial coefficients use integer lower indices and vanish outside the
ordinary range. Every sum and certificate is interpreted over the rationals.
-/

namespace HannaRows
open Finset



def z (N : ℕ) (l : ℤ) : ℚ :=
  if l < 0 then 0 else Nat.choose N l.toNat

theorem z_out (N : ℕ) (l : ℤ) (h : (N:ℤ) < l) : z N l = 0 := by
  rw [z, if_neg (by omega), Nat.choose_eq_zero_of_lt (show N < l.toNat by omega)]
  simp

theorem z_up (N : ℕ) (l : ℤ) :
    z (N+1) l * ((N:ℚ)+1-l) = z N l * ((N:ℚ)+1) := by
  by_cases hn : l < 0
  · simp [z, hn]
  by_cases h : l ≤ N+1
  · have ht : l.toNat ≤ N+1 := by omega
    have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq N l.toNat)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht] at e
    have hl : (l.toNat : ℚ) = l := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ l)
    push_cast at e
    rw [hl] at e
    simpa only [z, if_neg hn] using e.symm
  · rw [z_out _ _ (by omega), z_out _ _ (by omega), zero_mul, zero_mul]

theorem z_diag (N : ℕ) (l : ℤ) :
    z (N+1) l * (l:ℚ) = z N (l-1) * ((N:ℚ)+1) := by
  by_cases hn : l ≤ 0
  · rcases lt_or_eq_of_le hn with h | h
    · simp [z, h, show l-1 < 0 by omega]
    · subst l
      norm_num [z]
  have hl : ((l-1).toNat : ℚ) + 1 = l := by
    exact_mod_cast (show (((l-1).toNat : ℤ)+1) = l by omega)
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq N (l-1).toNat)
  push_cast at e
  rw [hl, show (l-1).toNat + 1 = l.toNat by omega, mul_comm] at e
  simpa only [z, if_neg (by omega : ¬ l < 0), if_neg (by omega : ¬ l-1 < 0)] using e.symm

/-- Product of the next j positive factors. -/
def rise (N : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => rise N j * ((N:ℚ)+j+1)

theorem rise_pos (N j : ℕ) : 0 < rise N j := by
  induction j with
  | zero => rw [rise]; norm_num
  | succ j ih => rw [rise]; positivity

def e (N j : ℕ) (l : ℤ) := z (N+j) l / rise N j

theorem e_zero (N : ℕ) (l : ℤ) : e N 0 l = z N l := by simp [e, rise]

theorem e_down (N j : ℕ) (l : ℤ) :
    e N (j+1) l * ((N:ℚ)+j+1-l) = e N j l := by
  rw [e, e, rise, div_mul_eq_mul_div]
  have h := z_up (N+j) l
  push_cast at h
  rw [show N+(j+1) = N+j+1 by omega, h]
  exact mul_div_mul_right _ _ (by positivity)

theorem e_left (N j : ℕ) (l : ℤ) :
    e N (j+1) l * (l:ℚ) = e N j (l-1) := by
  rw [e, e, rise, div_mul_eq_mul_div]
  have h := z_diag (N+j) l
  push_cast at h
  rw [show N+(j+1) = N+j+1 by omega, h]
  exact mul_div_mul_right _ _ (by positivity)

theorem e_shift (N : ℕ) (l : ℤ) :
    e (N+2) 5 l = e N 7 l * ((N:ℚ)+1) * (N+2 : ℚ) := by
  have h : rise N 7 = rise (N+2) 5 * (((N:ℚ)+1)*(N+2)) := by
    simp only [rise]
    push_cast
    ring
  rw [e, e, h, mul_assoc, div_mul_eq_mul_div,
      mul_div_mul_right _ _ (show ((N:ℚ)+1)*(N+2) ≠ 0 by positivity)]


def fall (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => x * fall (x-1) j

theorem lower (N d h : ℕ) (l : ℤ) :
    e N (d+h) l * fall ((N:ℚ)+d+h-l) h = e N d l := by
  induction h with
  | zero => simp [fall]
  | succ h ih =>
    rw [fall, ← mul_assoc, Nat.add_succ]
    push_cast
    rw [show (N:ℚ)+d+(h+1)-l = N+↑(d+h)+1-l by push_cast; ring, e_down]
    rw [show (N:ℚ)+↑(d+h)+1-l-1 = N+d+h-l by push_cast; ring, ih]

theorem shift (N d : ℕ) (l : ℤ) :
    e N d l * fall l d = z N (l-d) := by
  induction d generalizing l with
  | zero => simp [fall, e_zero]
  | succ d ih =>
    rw [fall, ← mul_assoc, e_left, ← Int.cast_one (R := ℚ), ← Int.cast_sub, ih]
    congr 1
    omega

def w (j : ℕ) (r n k : ℚ) := fall (3*k+r+5-n) (5-j) * fall (n-k) j

def t (r n k : ℕ) := (Nat.choose (2*k+r) k : ℚ) * e (2*k+r) 5 ((n:ℤ)-k)

theorem weighted (r n k j : ℕ) (hj : j ≤ 5) :
    w j r n k * t r n k =
    (Nat.choose (2*k+r) k : ℚ) * z (2*k+r) ((n:ℤ)-k-j) := by
  have h := lower (2*k+r) j (5-j) ((n:ℤ)-k)
  rw [Nat.add_sub_of_le hj] at h
  have hv : ((2*k+r:ℕ):ℚ)+j+↑(5-j:ℕ)-↑((n:ℤ)-k) = 3*(k:ℚ)+r+5-n := by
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [hv] at h
  have hs := shift (2*k+r) j ((n:ℤ)-k)
  rw [← h] at hs
  push_cast at hs
  rw [← hs]
  unfold w t
  ring

theorem padded (r n j : ℕ) (hj : j ≤ 5) (hn : j ≤ n) :
    a r (n-j) = ∑ k ∈ range (n+1), w j r n k * t r n k := by
  calc
    a r (n-j) = ∑ k ∈ range (n-j+1), w j r n k * t r n k := by
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      rw [weighted r n k j hj, z, if_neg (by omega),
          show ((n:ℤ)-k-j).toNat = n-j-k by omega]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      simp only [mem_range] at hk
      rw [weighted r n k j hj, z, if_pos (by omega), mul_zero]

theorem ends (r n : ℕ) : t r n (n+1) = 0 := by
  unfold t e z
  rw [if_pos (by omega), zero_div, mul_zero]


theorem e_step (N : ℕ) (l : ℤ) :
    e (N+2) 5 (l-1) * fall ((N:ℚ)+8-l) 3 =
    e N 5 l * l * ((N:ℚ)+1) * ((N:ℚ)+2) := by
  have h := lower N 4 3 (l-1)
  rw [show 4+3=7 by rfl] at h
  have he : (N:ℚ)+↑(4:ℕ)+↑(3:ℕ)-↑(l-1) = N+8-l := by push_cast; ring
  rw [he] at h
  rw [e_shift, e_left, ← h]
  ring

theorem binomial_step (r k : ℕ) :
    (Nat.choose (2*(k+1)+r) (k+1) : ℚ) * (k+1 : ℚ) * ((k:ℚ)+1+r) =
    (Nat.choose (2*k+r) k : ℚ) * (2*(k:ℚ)+r+1) * (2*(k:ℚ)+r+2) := by
  have h := z_up (2*k+r) k
  have h' := z_diag (2*k+r+1) ((k:ℤ)+1)
  rw [add_sub_cancel_right] at h'
  simp [z, show ¬(k:ℤ) < 0 by omega, show ¬(k:ℤ)+1 < 0 by omega] at h h'
  rw [show 2*(k+1)+r = 2*k+r+1+1 by omega]
  linear_combination ((k:ℚ)+1+r) * h' + (2*(k:ℚ)+r+2) * h

def leftFactor (r n k : ℚ) := k*(k+r)*fall (3*k+r+5-n) 3
def rightFactor (r n k : ℚ) := (2*k+r+1)^2*(2*k+r+2)^2*(n-k)

theorem step (r n k : ℕ) :
    t r n (k+1) * leftFactor r n (k+1) = t r n k * rightFactor r n k := by
  have he := e_step (2*k+r) ((n:ℤ)-k)
  rw [show (2*k+r:ℕ)+2 = 2*(k+1)+r by omega,
      show (n:ℤ)-k-1 = n-↑(k+1) by omega] at he
  have hl : ((2*k+r:ℕ):ℚ)+8-↑((n:ℤ)-k) = 3*((k:ℚ)+1)+r+5-n := by
    push_cast
    ring
  rw [hl] at he
  unfold t leftFactor rightFactor
  calc
    _ = ((Nat.choose (2*(k+1)+r) (k+1) : ℚ) * (k+1 : ℚ) * ((k:ℚ)+1+r)) *
        (e (2*(k+1)+r) 5 ((n:ℤ)-↑(k+1)) * fall (3*((k:ℚ)+1)+r+5-n) 3) := by ring
    _ = _ := by
      rw [binomial_step, he]
      push_cast
      ring



def kernel (r n k p q u v y z : ℚ) :=
  p*w 0 r n k + q*w 1 r n k + u*w 2 r n k + v*w 3 r n k + y*w 4 r n k + z*w 5 r n k

theorem telescope (r n : ℕ) (hn : 5 ≤ n) (p q u v y z : ℚ) (G : ℕ → ℚ)
    (hl : G 0 = 0) (hr : G (n+1) = 0)
    (h : ∀ k : ℕ, kernel r n k p q u v y z * t r n k = G (k+1) - G k) :
    combine r n p q u v y z = 0 := by
  unfold combine
  have start := padded r n 0 (by decide) (by omega)
  rw [Nat.sub_zero] at start
  rw [start, padded r n 1 (by decide) (by omega),
      padded r n 2 (by decide) (by omega), padded r n 3 (by decide) (by omega),
      padded r n 4 (by decide) (by omega), padded r n 5 (by decide) (by omega)]
  simp only [mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ k ∈ range (n+1), (G (k+1)-G k) := by
      apply sum_congr rfl
      intro k _
      rw [← h, kernel]
      ring
    _ = 0 := by rw [sum_range_sub, hl, hr, sub_self]


/- h = 2n+r and z = n(n+r). These six coefficients work for every row. -/






def multiplier (h : ℚ) := (h-1)*(h+1)*(h+2)

set_option maxHeartbeats 5000000 in
theorem uniform_identity (r n k : ℚ) :
    let h := 2*n+r
    let z := n*(n+r)
    kernel r n k (d0 h z) (d1 h z) (d2 h z) (d3 h) (d4 h) (d5 h) =
    multiplier h * (rightFactor r n k - leftFactor r n k) := by
  simp only [kernel, d0, d1, d2, d3, d4, d5, w, Nat.reduceSub, fall,
             leftFactor, rightFactor, multiplier]
  ring

def G (r n k : ℕ) :=
  multiplier (2*(n:ℚ)+r) * (t r n k * leftFactor r n k)

/-- A single five-lag recurrence for all rows A137634(r,n). -/
theorem all_rows (r n : ℕ) (hn : 5 ≤ n) :
    let h : ℚ := 2*(n:ℚ)+r
    let z : ℚ := (n:ℚ)*(n+r)
    combine r n (d0 h z) (d1 h z) (d2 h z) (d3 h) (d4 h) (d5 h) = 0 := by
  dsimp only
  apply telescope r n hn _ _ _ _ _ _ (G r n)
  · simp [G, leftFactor]
  · simp [G, ends]
  · intro k
    rw [uniform_identity]
    unfold G
    push_cast
    rw [step]
    ring


/- The lower-degree coefficients specifically conjectured for row 2. -/







def Q (n k : ℚ) := 2*((140*n^2+517*n+90)*k^2 +
  (6*n^3+86*n^2+697*n-30)*k + 6*(n-2)*(n-3)*(n-4))

def L (n k : ℚ) := (k+2)*fall (3*k+7-n) 3
def R (n k : ℚ) := 4*(2*k+3)^2*(k+2)*(n-k)

def U (n k : ℕ) := t 2 n k / ((k:ℚ)+1)

theorem recover (n k : ℕ) : t 2 n k = ((k:ℚ)+1) * U n k := by
  rw [U, mul_div_cancel₀ _ (by positivity)]

theorem row_step (n k : ℕ) : U n (k+1) * L n (k+1) = U n k * R n k := by
  have h := step 2 n k
  rw [recover, recover] at h
  push_cast at h
  unfold leftFactor rightFactor at h
  rw [show 3*((k:ℚ)+1)+2+5-n = 3*((k:ℚ)+1)+7-n by ring] at h
  apply mul_left_cancel₀ (show ((k:ℚ)+1)*((k:ℚ)+2) ≠ 0 by positivity)
  unfold L R
  linear_combination h

set_option maxHeartbeats 3000000 in
theorem special_identity (n k : ℚ) :
    (k+1)*kernel 2 n k (c0 n) (c1 n) (c2 n) (c3 n) (c4 n) (c5 n) =
    R n k * Q n (k+1) - L n k * Q n k := by
  simp only [kernel, c0, c1, c2, c3, c4, c5, w, Nat.reduceSub, fall, R, L, Q]
  ring

def H (n k : ℕ) := U n k * L n k * Q n k

theorem start_two (n : ℕ) (hn : 5 ≤ n) : H n 0 = 0 := by
  have h := lower 2 2 3 n
  have h0 : e 2 2 n = 0 := by
    rw [e, z_out _ _ (by omega), zero_div]
  rw [h0] at h
  norm_num at h
  have hz : t 2 n 0 * fall (7-(n:ℚ)) 3 = 0 := by
    simpa [t] using h
  unfold H U L
  norm_num
  exact Or.inl (mul_eq_zero.mp hz)

theorem row_two (n : ℕ) (hn : 5 ≤ n) :
    combine 2 n (c0 n) (c1 n) (c2 n) (c3 n) (c4 n) (c5 n) = 0 := by
  apply telescope 2 n hn _ _ _ _ _ _ (H n) (start_two n hn)
  · simp [H, U, ends]
  · intro k
    unfold H
    push_cast
    rw [row_step, recover]
    linear_combination U n k * special_identity n k

theorem initial : a 2 0 = 1 ∧ a 2 1 = 6 ∧ a 2 2 = 32 ∧ a 2 3 = 170 ∧ a 2 4 = 899 := by
  norm_num [a, Finset.sum_range_succ, Nat.choose]

noncomputable section
open PowerSeries





theorem theta_coeff (n : ℕ) (f : PowerSeries ℚ) :
    coeff n (theta f) = n * coeff n f := by
  cases n with
  | zero => simp only [theta, coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  | succ m =>
    rw [theta, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]



theorem quad_coeff (n : ℕ) (u v c : ℚ) (f : PowerSeries ℚ) :
    coeff n (quad u v c f) = (u*n^2 + v*n + c)*coeff n f := by
  simp only [quad, map_add, coeff_C_mul, theta_coeff]
  ring



set_option maxHeartbeats 2000000 in
theorem differential_eq : differential series = C 48 + X * C 48 := by
  apply PowerSeries.ext
  intro n
  rcases initial with ⟨h₀,h₁,h₂,h₃,h₄⟩
  simp only [differential, map_add, quad_coeff, coeff_X_pow_mul', series, coeff_mk]
  match n with
  | 0 | 1 | 2 | 3 | 4 =>
    norm_num [h₀,h₁,h₂,h₃,h₄, coeff_X, coeff_C, coeff_succ_X_mul, coeff_zero_X_mul]
  | n+5 =>
    have h := row_two (n+5) (by omega)
    unfold combine c0 c1 c2 c3 c4 c5 at h
    simp only [if_pos (by omega : 1 ≤ n+5), if_pos (by omega : 2 ≤ n+5),
      if_pos (by omega : 3 ≤ n+5), if_pos (by omega : 4 ≤ n+5),
      if_pos (by omega : 5 ≤ n+5), coeff_succ_X_mul, coeff_C,
      if_neg (by omega : n+5 ≠ 0), if_neg (by omega : n+4 ≠ 0)]
    push_cast at h ⊢
    linear_combination h

theorem homogeneous : theta (theta (differential series)) - theta (differential series) = 0 := by
  rw [differential_eq]
  simp [theta, derivative_C, derivative_X]

end
/-- The two recurrences, with the generating function equation for A137637. -/
theorem main :
    (∀ r n : ℕ, 5 ≤ n →
      let h : ℚ := 2*(n:ℚ)+r
      let z : ℚ := (n:ℚ)*(n+r)
      combine r n (d0 h z) (d1 h z) (d2 h z) (d3 h) (d4 h) (d5 h) = 0) ∧
    (∀ n : ℕ, 5 ≤ n →
      combine 2 n (c0 n) (c1 n) (c2 n) (c3 n) (c4 n) (c5 n) = 0) ∧
    (theta (theta (differential series)) - theta (differential series) = 0) :=
  ⟨all_rows, row_two, homogeneous⟩

/- Axiom audit of all explicit named declarations. -/

end HannaRows

open HannaRows

theorem solution :
    (∀ r n : ℕ, 5 ≤ n →
      let h : ℚ := 2*(n:ℚ)+r
      let z : ℚ := (n:ℚ)*(n+r)
      combine r n (d0 h z) (d1 h z) (d2 h z) (d3 h) (d4 h) (d5 h) = 0) ∧
    (∀ n : ℕ, 5 ≤ n →
      combine 2 n (c0 n) (c1 n) (c2 n) (c3 n) (c4 n) (c5 n) = 0) ∧
    (theta (theta (differential series)) - theta (differential series) = 0) := HannaRows.main

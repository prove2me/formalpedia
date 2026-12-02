-- Prove2me | solution 1 for LefebvreVariations.antihydra_counter_nonneg_le_400000
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:07:21.155168+00:00
-- url     : https://prove2.me/submissions/66e405d0-83c3-421b-ad2b-06378127a61b

import Mathlib

namespace AntihydraCheck

/-- Kernel-forcing: `force n k = k n`, but the kernel must reduce `n` to a literal first. -/
def force (n : Nat) (k : Nat → Bool) : Bool := Nat.rec (k 0) (fun p _ => k (p + 1)) n

theorem force_eq (n : Nat) (k : Nat → Bool) : force n k = k n := by
  cases n <;> rfl

/-- Run `j` steps of the Antihydra map from `(a, b)` with `b` kept as a `Nat`, failing if `b`
would go negative, then continue with `c`. -/
def refC (j : Nat) : Nat → Nat → (Nat → Nat → Bool) → Bool :=
  Nat.rec (fun a b c => c a b)
    (fun _ ih a b c => cond (Nat.beq (a % 2) 0) (ih (a + a / 2) (b + 2) c)
      (and (Nat.blt 0 b) (ih (a + a / 2) (b - 1) c))) j

theorem refC_zero (a b : Nat) (c : Nat → Nat → Bool) : refC 0 a b c = c a b := rfl

theorem refC_succ (j a b : Nat) (c : Nat → Nat → Bool) :
    refC (j + 1) a b c = if a % 2 = 0 then refC j (a + a / 2) (b + 2) c
      else (decide (0 < b) && refC j (a + a / 2) (b - 1) c) := by
  have hb : Nat.blt 0 b = decide (0 < b) := by
    cases b <;> rfl
  show cond (Nat.beq (a % 2) 0) (refC j (a + a / 2) (b + 2) c)
    (and (Nat.blt 0 b) (refC j (a + a / 2) (b - 1) c)) = _
  rw [hb]
  by_cases h : a % 2 = 0
  · rw [if_pos h, h]; rfl
  · rw [if_neg h, show a % 2 = 1 by omega]; rfl

theorem refC_add (i j a b : Nat) (c : Nat → Nat → Bool) :
    refC (i + j) a b c = refC i a b (fun a' b' => refC j a' b' c) := by
  induction i generalizing a b with
  | zero => simp [refC_zero]
  | succ i ih =>
    rw [show i + 1 + j = (i + j) + 1 by omega, refC_succ, refC_succ, ih, ih]

theorem refC_mono (j a b : Nat) (c d : Nat → Nat → Bool)
    (hcd : ∀ x y, c x y = true → d x y = true) (h : refC j a b c = true) :
    refC j a b d = true := by
  induction j generalizing a b with
  | zero => exact hcd _ _ h
  | succ j ih =>
    rw [refC_succ] at h ⊢
    split_ifs at h ⊢
    · exact ih _ _ h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩

theorem refC_split (j q r b : Nat) (c : Nat → Nat → Bool) :
    refC j (2 ^ j * q + r) b c = refC j r b (fun r' b' => c (3 ^ j * q + r') b') := by
  induction j generalizing q r b with
  | zero => simp [refC_zero]
  | succ j ih =>
    have e1 : 2 ^ (j + 1) * q = 2 * (2 ^ j * q) := by ring
    have e2 : 2 ^ j * (3 * q) = 3 * (2 ^ j * q) := by ring
    have hpar : (2 ^ (j + 1) * q + r) % 2 = r % 2 := by
      rw [e1]; omega
    have hf : 2 ^ (j + 1) * q + r + (2 ^ (j + 1) * q + r) / 2 = 2 ^ j * (3 * q) + (r + r / 2) := by
      rw [e1, e2]; omega
    rw [refC_succ, refC_succ, hpar, hf, ih, ih, pow_succ,
      show 3 ^ j * (3 * q) = 3 ^ j * 3 * q by ring]

/-- `m` chunks of 64 steps; the chunk's effect on the high part is multiplication by `3 ^ 64`. -/
def fast (m : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih a b => refC 64 (a % 18446744073709551616) b fun r b' =>
      force (3433683820292512484657849089281 * (a / 18446744073709551616) + r) fun a' =>
        force b' fun b'' => ih a' b'') m

theorem fast_sound (m a b : Nat) (h : fast m a b = true) :
    refC (64 * m) a b (fun _ _ => true) = true := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
    change refC 64 (a % 18446744073709551616) b (fun r b' =>
      force (3433683820292512484657849089281 * (a / 18446744073709551616) + r) fun a' =>
        force b' fun b'' => fast m a' b'') = true at h
    simp only [force_eq] at h
    rw [show 64 * (m + 1) = 64 + 64 * m by ring, refC_add]
    have ha : a = 2 ^ 64 * (a / 18446744073709551616) + a % 18446744073709551616 := by
      norm_num; omega
    rw [ha, refC_split]
    refine refC_mono _ _ _ _ _ (fun x y hxy => ?_) h
    norm_num
    exact ih _ _ hxy

theorem check_400000 : fast 6250 8 0 = true := by decide +kernel

theorem seq_sound (a : Nat → Nat) (b : Nat → Int)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ k n (bn : Nat), b n = bn → refC k (a n) bn (fun _ _ => true) = true →
      ∀ j, j ≤ k → b (n + j) ≥ 0 := by
  intro k
  induction k with
  | zero =>
    intro n bn hb _ j hj
    obtain rfl : j = 0 := by omega
    simp [hb]
  | succ k ih =>
    intro n bn hb h j hj
    have hf : a (n + 1) = a n + a n / 2 := by rw [a_rec]; omega
    rcases j with _ | j
    · simp [hb]
    rw [show n + (j + 1) = (n + 1) + j by ring]
    rw [refC_succ] at h
    split_ifs at h with hpar
    · refine ih (n + 1) (bn + 2) ?_ (by rwa [hf]) j (by omega)
      rw [b_rec, if_pos hpar, hb]; push_cast; ring
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ih (n + 1) (bn - 1) ?_ (by rw [hf]; exact h.2) j (by omega)
      rw [b_rec, if_neg hpar, hb]; omega

end AntihydraCheck

theorem solution
    (a : Nat → Nat) (b : Nat → Int)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ n, n ≤ 400000 → b n ≥ 0 := by
  intro n hn
  have h := AntihydraCheck.fast_sound 6250 8 0 AntihydraCheck.check_400000
  rw [← a_ini] at h
  have := AntihydraCheck.seq_sound a b a_rec b_rec (64 * 6250) 0 0 (by simp [b_ini]) h n
    (by omega)
  simpa using this

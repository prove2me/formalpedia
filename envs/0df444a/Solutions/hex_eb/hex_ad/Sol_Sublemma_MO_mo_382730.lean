-- Prove2me | solution 1 for Sublemma.MO.mo_382730
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:55.765697+00:00
-- url     : https://prove2.me/submissions/d8397547-14c8-4bdc-9e8e-23254209687f

import Mathlib

set_option autoImplicit false

private def encode (p : ℕ × ℕ) : Bool × ℕ × ℕ :=
  if p.1 ≤ p.2 then (true, p.1, p.2 % 256) else (false, p.2, p.1 % 256)

-- Same argument as the merged proof (commit 7cd6a276, Marcus Buffett): both coordinates are below
-- 3N, and for a fixed smaller coordinate the larger one is determined modulo 256, so `encode`
-- injects S into a set of size 1536N.
theorem solution : ∀ (N a b : ℕ) (α : ℝ), 0 < N → 1 < α → α < 2 →
    (N : ℝ)/2 < a+b → a+b < 2*N →
    ∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧
      |(p.1:ℝ)^2 + (p.2:ℝ)^2 - ((a:ℝ)^2 + (b:ℝ)^2)| < (N:ℝ)^α ∧
      |(p.1:ℝ)^3 + (p.2:ℝ)^3 - ((a:ℝ)^3 + (b:ℝ)^3)| < (N:ℝ)^α) →
    S.card ≤ 2304*N := by
  intro N a b α hN _ hα hab hsum S good
  have npos : (0:ℝ) < N := by exact_mod_cast hN
  have hr : (N:ℝ)^α ≤ (N:ℝ)^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ N by exact_mod_cast hN) hα.le
  have hab' : (a:ℝ)+b < 2*N := by exact_mod_cast hsum
  have small (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 3*N ∧ p.2 < 3*N := by
    have hs := ((abs_lt.mp (good p hp).2.2.1).2).trans_le hr
    have : (p.1:ℝ) < 3*N ∧ (p.2:ℝ) < 3*N := by
      constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg b),
        Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2,
        Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    exact_mod_cast this
  by_cases low : N ≤ 256
  · exact (Finset.card_le_card fun p hp => Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (small p hp).1, Finset.mem_range.mpr (small p hp).2⟩).trans
      (by simp; nlinarith [Nat.mul_le_mul_right N low])
  have large : (256:ℝ) ≤ N := by exact_mod_cast (show 256 ≤ N by omega)
  let V := (a:ℝ)^3 + (b:ℝ)^3
  have baseline : (N:ℝ)^3 ≤ 64*V := by
    rcases le_total a b with h | h <;> have h' := (Nat.cast_le (α := ℝ)).2 h
    · have ht := pow_le_pow_left₀ npos.le (show (N:ℝ) ≤ 4*b by linarith) 3
      dsimp [V]; nlinarith [show (0:ℝ) ≤ (a:ℝ)^3 by positivity]
    · have ht := pow_le_pow_left₀ npos.le (show (N:ℝ) ≤ 4*a by linarith) 3
      dsimp [V]; nlinarith [show (0:ℝ) ≤ (b:ℝ)^3 by positivity]
  have gap (i j k : ℕ) (hij : i ≤ j) (gap : j+256 ≤ k)
      (hj : |(i:ℝ)^3 + (j:ℝ)^3 - V| < (N:ℝ)^α)
      (hk : |(i:ℝ)^3 + (k:ℝ)^3 - V| < (N:ℝ)^α) : False := by
    have h₂ := (abs_lt.mp hj).1
    have hc := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ))
      (show (i:ℝ) ≤ j by exact_mod_cast hij) 3
    have big : (N:ℝ) ≤ 8*j := by
      by_contra! hn
      have hg := pow_le_pow_left₀ (by positivity : 0 ≤ 8*(j:ℝ)) hn.le 3
      nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr large)]
    have hh := pow_le_pow_left₀ npos.le big 2
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+256)
      (show (j:ℝ)+256 ≤ k by exact_mod_cast gap) 3
    have h₁ := (abs_lt.mp hk).2
    nlinarith [sq_nonneg (j:ℝ), show (0:ℝ) ≤ j by positivity]
  have unique (i j k : ℕ) (hj : i ≤ j) (hk : i ≤ k) (hm : j%256 = k%256)
      (x : |(i:ℝ)^3 + (j:ℝ)^3 - V| < (N:ℝ)^α)
      (y : |(i:ℝ)^3 + (k:ℝ)^3 - V| < (N:ℝ)^α) : j = k := by
    by_contra hn
    rcases (show j+256 ≤ k ∨ k+256 ≤ j by omega) with h|h
    · exact gap i j k hj h x y
    · exact gap i k j hk h y x
  let T := (Finset.univ : Finset Bool) ×ˢ (Finset.range (3*N) ×ˢ Finset.range 256)
  refine (Finset.card_le_card_of_injOn (t := T) encode (fun p hp => ?_) ?_).trans
    (by simp [T]; omega)
  · have hh := small p hp
    by_cases h : p.1 ≤ p.2 <;> simp [encode, T, h, hh.1, hh.2, Nat.mod_lt _ (by decide : 0 < 256)]
  rintro ⟨i,j⟩ hp ⟨k,l⟩ hq eq
  have x := (good _ hp).2.2.2
  have y := (good _ hq).2.2.2
  change |(i:ℝ)^3 + (j:ℝ)^3 - V| < (N:ℝ)^α at x
  change |(k:ℝ)^3 + (l:ℝ)^3 - V| < (N:ℝ)^α at y
  by_cases h : i ≤ j <;> by_cases t : k ≤ l <;> simp [encode, h, t] at eq
  · obtain ⟨rfl,hm⟩ := eq
    exact Prod.ext rfl (unique i j l h t hm x y)
  · obtain ⟨rfl,hm⟩ := eq
    exact Prod.ext (unique j i k (by omega) (by omega) hm
      (by rwa [add_comm] at x) (by rwa [add_comm] at y)) rfl

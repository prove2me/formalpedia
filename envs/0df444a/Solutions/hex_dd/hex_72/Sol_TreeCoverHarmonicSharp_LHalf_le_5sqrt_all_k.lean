-- Prove2me | solution 1 for TreeCoverHarmonicSharp.LHalf_le_5sqrt_all_k
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:09:18.548025+00:00
-- url     : https://prove2.me/submissions/5d638501-5186-411c-aae1-5c845b42bd3b

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open TreeCoverHarmonicSharp

private theorem fuel_ge_k (k : Nat) : ∀ f g, k ≤ f → k ≤ g →
    LHalfFuel f k = LHalfFuel g k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro f g hf hg
    by_cases h : k ≤ 24
    · cases f <;> cases g <;> simp [LHalfFuel, h]
    · cases f with
      | zero => omega
      | succ f =>
        cases g with
        | zero => omega
        | succ g =>
          simp only [LHalfFuel, if_neg h]
          rw [ih ((k + 1) / 2) (by omega) f g (by omega) (by omega)]

private theorem recurrence_cert (k : Nat) (hk : 25 ≤ k) :
    LHalf k = LHalf ((k + 1) / 2) + bGrid (k / 2) := by
  unfold LHalf
  cases k with
  | zero => omega
  | succ k =>
    rw [LHalfFuel, if_neg (by omega)]
    rw [fuel_ge_k ((k.succ + 1) / 2) k ((k.succ + 1) / 2) (by omega) (Nat.le_refl _)]

open TreeCoverHarmonicSharp

private theorem fuel_at_depth (f : Nat) : ∀ g k, f ≤ g → k ≤ 24 * 2^f →
    LHalfFuel f k = LHalfFuel g k := by
  induction f with
  | zero =>
    intro g k _ hk
    have h : k ≤ 24 := by simpa using hk
    cases g <;> simp [LHalfFuel, h]
  | succ f ih =>
    intro g k hg hk
    cases g with
    | zero => omega
    | succ g =>
      by_cases h : k ≤ 24
      · simp [LHalfFuel, h]
      · simp only [LHalfFuel, if_neg h]
        rw [ih g ((k + 1) / 2) (by omega) (by rw [Nat.pow_succ, ← Nat.mul_assoc] at hk; omega)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checked_table : checkBase500 = true := by decide

private theorem small_cert (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 493) :
    LHalf k * LHalf k ≤ 25 * k := by
  have ht := checked_table
  unfold checkBase500 at ht
  let hi := (k - 1) / 20
  let lo := (k - 1) % 20
  have h1 : hi ∈ List.range 25 := by
    rw [List.mem_range]
    dsimp [hi]
    omega
  have h2 : lo ∈ List.range 20 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hb := List.all_eq_true.mp (List.all_eq_true.mp ht hi h1) lo h2
  have hEq : 20 * hi + lo + 1 = k := by
    dsimp [hi, lo]
    omega
  simp only [hEq, decide_eq_true_eq] at hb
  have hFuel : LHalf k = LHalfFuel 5 k := by
    unfold LHalf
    by_cases h : 5 ≤ k
    · exact (fuel_at_depth 5 k k h (by change k ≤ 768; omega)).symm
    · have hf : k ≤ 24 * 2^k := by
        have hp := Nat.two_pow_pos k
        omega
      exact fuel_at_depth k 5 k (by omega) hf
  rw [hFuel]
  exact hb

open TreeCoverHarmonicSharp

private theorem sharp_sq (m s : Nat) (hs : 1 ≤ s) (hmin : ((s - 1) / 2) * (s / 2) < m) :
    (s - 1) * (s - 1) + 3 ≤ 4 * m := by
  let r := (s - 1) / 2
  have hpar : s - 1 = 2 * r ∨ s - 1 = 2 * r + 1 := by
    dsimp [r]
    omega
  change r * (s / 2) < m at hmin
  rcases hpar with hp | hp
  · have hd : s / 2 = r := by omega
    rw [hd] at hmin
    rw [hp]
    nlinarith
  · have hd : s / 2 = r + 1 := by omega
    rw [hd] at hmin
    rw [hp]
    nlinarith

private def rect (a : Nat) : Nat := (a / 2) * ((a + 1) / 2)

private theorem grid_spec (m fuel : Nat) : ∀ s, m ≤ rect (s + fuel) →
    (0 < s → rect (s - 1) < m) →
    m ≤ rect (bGridAux m fuel s) ∧
      (0 < bGridAux m fuel s → rect (bGridAux m fuel s - 1) < m) := by
  induction fuel with
  | zero =>
    intro s he hh
    simpa [bGridAux] using And.intro (show m ≤ rect s by simpa using he) hh
  | succ fuel ih =>
    intro s he hh
    by_cases h : m ≤ rect s
    · have heq : bGridAux m (fuel + 1) s = s := by
        rw [bGridAux]
        change (if m ≤ rect s then s else bGridAux m fuel (s+1)) = s
        rw [if_pos h]
      rw [heq]
      exact ⟨h, hh⟩
    · have heq : bGridAux m (fuel + 1) s = bGridAux m fuel (s + 1) := by
        rw [bGridAux]
        change (if m ≤ rect s then s else bGridAux m fuel (s+1)) = _
        rw [if_neg h]
      rw [heq]
      apply ih
      · rw [show s + 1 + fuel = s + (fuel + 1) by omega]
        exact he
      · intro _
        simpa using Nat.lt_of_not_ge h

private theorem grid_cert (m : Nat) (hm : 1 ≤ m) :
    (bGrid m - 1) * (bGrid m - 1) + 3 ≤ 4 * m ∧
    (bGrid m / 2) * ((bGrid m + 1) / 2) ≥ m := by
  have hreach : m ≤ rect (0 + (2 * m + 2)) := by
    unfold rect
    have h1 : (0 + (2 * m + 2)) / 2 = m + 1 := by omega
    have h2 : (0 + (2 * m + 2) + 1) / 2 = m + 1 := by omega
    rw [h1, h2]
    nlinarith
  obtain ⟨hf, hp⟩ := grid_spec m (2 * m + 2) 0 hreach (by omega)
  change m ≤ rect (bGrid m) at hf
  change (0 < bGrid m → rect (bGrid m - 1) < m) at hp
  have hpos : 0 < bGrid m := by
    by_contra! h
    have he : bGrid m = 0 := by omega
    rw [he] at hf
    have hf' : m ≤ 0 := hf
    omega
  have hlt := hp hpos
  have he : bGrid m - 1 + 1 = bGrid m := by omega
  unfold rect at hlt
  rw [he] at hlt
  exact ⟨sharp_sq m (bGrid m) hpos hlt, hf⟩
private theorem square_step_cert (a b m q k : ℕ) (hm : 247 ≤ m) (hq : q ≤ m + 1)
    (hk : 2 * m ≤ k) (hb1 : 1 ≤ b) (ha : a*a ≤ 25*q)
    (hb : (b-1)*(b-1)+3 ≤ 4*m) : (a+b)*(a+b) ≤ 25*k := by
  let A : ℝ := a
  let B : ℝ := (b-1 : ℕ)
  have ham : A*A ≤ 25*(q : ℝ) := by dsimp [A]; exact_mod_cast ha
  have hbm : B*B+3 ≤ 4*(m : ℝ) := by dsimp [B]; exact_mod_cast hb
  have hqr : (q : ℝ) ≤ (m : ℝ)+1 := by exact_mod_cast hq
  have hmr : (247 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hkr : 2*(m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAB : 20*(A+B)^2 ≤ 980*(m : ℝ)+490 := by
    nlinarith [sq_nonneg (2*A-5*B)]
  have hr : 110*(A+B+1)^2 ≤ 111*(A+B)^2+12210 := by
    nlinarith [sq_nonneg (A+B-110)]
  have hdone : (A+B+1)^2 ≤ 25*(k : ℝ) := by
    linarith only [hAB, hr, hmr, hkr]
  have hB : (b : ℝ) = B+1 := by
    dsimp [B]
    exact_mod_cast (show b = (b-1) + 1 by omega)
  have hcast : ((a : ℝ)+(b : ℝ))*((a : ℝ)+(b : ℝ)) ≤ 25*(k : ℝ) := by
    change (A+(b : ℝ))*(A+(b : ℝ)) ≤ _
    rw [hB]
    simpa [pow_two, add_assoc] using hdone
  exact_mod_cast hcast

theorem solution (k : ℕ) (hk : 1 ≤ k) : LHalf k * LHalf k ≤ 25 * k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hsmall : k ≤ 493
    · exact small_cert k hk hsmall
    · let m := k / 2
      let q := (k + 1) / 2
      have hq : 1 ≤ q ∧ q < k := by dsimp [q]; omega
      have hm : 247 ≤ m := by dsimp [m]; omega
      have hr := recurrence_cert k (by omega)
      obtain ⟨hg, hf⟩ := grid_cert m (by omega)
      have hbp : 1 ≤ bGrid m := by
        by_contra! hn
        have he : bGrid m = 0 := by omega
        rw [he] at hf
        omega
      rw [hr]
      exact square_step_cert (LHalf q) (bGrid m) m q k hm
        (by dsimp [q, m]; omega) (by dsimp [m]; omega) hbp (ih q hq.2 hq.1) hg

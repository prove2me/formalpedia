-- Prove2me | solution 1 for NullConeRadiative.spherical_mode_count_cubic_remainder
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:13:23.041216+00:00
-- url     : https://prove2.me/submissions/c83ff2bd-c41d-49c7-a903-301e5487fa27

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Finset

-- BEGIN SOLUTION HELPERS
private theorem angular_rows (n : ℕ) :
    (∑ q ∈ range n, 2*(2*(q+2)+1)) = 2*n*(n+4) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem angular_error (m : ℕ) :
    let d := Nat.sqrt m
    let A := ∑ q ∈ range d, if (q+1)*(q+4) ≤ m then 2*(2*(q+2)+1) else 0
    A ≤ 2*m + 8*d ∧ 2*m ≤ A + 8*d + 8 := by
  intro d A
  have hd : d^2 ≤ m := Nat.sqrt_le' _
  have hd' : m < (d+1)^2 := Nat.lt_succ_sqrt' _
  have upper : A ≤ 2*d*(d+4) := by
    rw [← angular_rows d]
    exact sum_le_sum fun q _ => by split_ifs <;> omega
  have lower : 2*(d-2)*(d-2+4) ≤ A := by
    rw [← angular_rows (d-2)]
    calc
      _ = ∑ q ∈ range (d-2), (if (q+1)*(q+4) ≤ m then 2*(2*(q+2)+1) else 0) := by
        apply sum_congr rfl
        intro q hq
        have h := mem_range.mp hq
        have hqd : q+3 ≤ d := by omega
        have hs := Nat.pow_le_pow_left hqd 2
        rw [if_pos (show (q+1)*(q+4) ≤ m by nlinarith)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun _ _ _ => Nat.zero_le _)
  constructor
  · nlinarith
  · by_cases h : 2 ≤ d
    · have h2 : d - 2 + 2 = d := Nat.sub_add_cancel h
      have balance : 2*d^2 = 2*(d-2)*(d-2+4)+8 := calc
        2*d^2 = 2*(d-2+2)^2 := by rw [h2]
        _ = _ := by ring
      nlinarith only [lower,hd',balance]
    · interval_cases d <;> simp_all <;> omega

theorem solution (N : ℕ) :
    let angular := fun m : ℕ => ∑ q ∈ range (Nat.sqrt m),
      if (q+1)*(q+4) ≤ m then 2*(2*(q+2)+1) else 0
    let count := ∑ k ∈ range N, angular (N^2 - (k+1)^2)
    |3*(count : ℝ) - 4*(N:ℝ)^3| ≤ 32*((N:ℝ)+1)^2 := by
  intro angular count
  let m (k : ℕ) := N^2 - (k+1)^2
  have single (k : ℕ) (hk : k ∈ range N) :
      |(angular (m k) : ℝ) - 2*((N:ℝ)^2-((k:ℝ)+1)^2)| ≤ 8*(N:ℝ)+8 := by
    have hk' : k+1 ≤ N := mem_range.mp hk
    have hpow := Nat.pow_le_pow_left hk' 2
    have hm : ((m k : ℕ):ℝ) = (N:ℝ)^2-((k:ℝ)+1)^2 := by
      dsimp [m]; rw [Nat.cast_sub hpow]; push_cast; ring
    have dN : Nat.sqrt (m k) ≤ N := by
      have h := Nat.sqrt_le' (m k)
      have up : m k ≤ N^2 := Nat.sub_le _ _
      nlinarith
    obtain ⟨ha,hb⟩ := angular_error (m k)
    change angular (m k) ≤ 2*(m k)+8*Nat.sqrt (m k) at ha
    change 2*(m k) ≤ angular (m k)+8*Nat.sqrt (m k)+8 at hb
    have upper : (angular (m k) : ℝ) ≤ 2*(m k : ℝ) + 8*(N:ℝ) := by
      exact_mod_cast (show angular (m k) ≤ 2*m k+8*N by omega)
    have lower : 2*(m k : ℝ) ≤ (angular (m k) : ℝ)+8*(N:ℝ)+8 := by
      exact_mod_cast (show 2*m k ≤ angular (m k)+8*N+8 by omega)
    rw [← hm]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have squares (n : ℕ) : 6*(∑ k ∈ range n, ((k:ℝ)+1)^2) = (n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; push_cast; nlinarith
  let discrepancy (k : ℕ) := (angular (m k) : ℝ) - 2*((N:ℝ)^2-((k:ℝ)+1)^2)
  have err : |∑ k ∈ range N, discrepancy k| ≤ (N:ℝ)*(8*(N:ℝ)+8) := by
    calc
      _ ≤ ∑ k ∈ range N, |discrepancy k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range N, (8*(N:ℝ)+8) := sum_le_sum single
      _ = _ := by simp [nsmul_eq_mul, mul_add]
  have eqn : 3*(count:ℝ)-4*(N:ℝ)^3 =
      3*(∑ k ∈ range N, discrepancy k) - 3*(N:ℝ)^2-(N:ℝ) := by
    simp only [count,discrepancy,m,sum_sub_distrib,← mul_sum,Nat.cast_sum,sum_const,card_range,nsmul_eq_mul]
    nlinarith only [squares N]
  rw [eqn]
  obtain ⟨neg,pos⟩ := abs_le.mp err
  exact abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α:=ℝ) N],by nlinarith [Nat.cast_nonneg (α:=ℝ) N]⟩

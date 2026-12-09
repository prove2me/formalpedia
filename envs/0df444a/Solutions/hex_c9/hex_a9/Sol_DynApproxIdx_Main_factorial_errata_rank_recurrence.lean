-- Prove2me | solution 1 for DynApproxIdx.Main.factorial_errata_rank_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:33:49.039304+00:00
-- url     : https://prove2.me/submissions/fc150a3b-4527-4753-b608-9f84309e1c21

import Definitions.hex_f2.hex_2d.Def_DynApproxIdx_Main_ErrataRankBudget
open DynApproxIdx.Main.ErrataRankBudget

private theorem hockey (k b n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (i+b).choose k) ≤ (n+b+1).choose (k+1) := by
  induction n with
  | zero => simp [Nat.choose_succ_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.choose_succ_succ]
    have hn : n+1+b=n+b+1 := by omega
    rw [hn]
    exact (Nat.add_le_add_right ih _).trans_eq (Nat.add_comm ..)

private theorem envelope (T : ℕ → ℕ → ℕ) (A s B e : ℕ) (h : RankedWork T A s B e) (k j : ℕ) :
    T k j ≤ B*(j+s*k+1)^e * (A+1)^k * (j+(s+1)*k).choose k := by
  induction k generalizing j with
  | zero => simpa using h.1 j
  | succ k ih =>
    let U := B*(j+s*(k+1)+1)^e
    let V := (A+1)^k
    let Q := (j+(s+1)*(k+1)).choose (k+1)
    have qpos : 1≤Q := Nat.choose_pos (by nlinarith)
    have vpos : 1≤V := show 0 < (A+1)^k from pow_pos (by omega) _
    have d0 : B*(j+1)^e ≤ U := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      omega
    have sums : (∑ i ∈ Finset.range (j+s+1),T k i) ≤ U*V*Q := by
      calc
        _ ≤ ∑ i ∈ Finset.range (j+s+1), (U*V)*(i+(s+1)*k).choose k := by
          apply Finset.sum_le_sum
          intro i hi
          apply (ih i).trans
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_left
          have hr := Finset.mem_range.mp hi
          simp [Nat.mul_succ];omega
        _ = (U*V)*∑ i ∈ Finset.range (j+s+1),(i+(s+1)*k).choose k := (Finset.mul_sum ..).symm
        _ ≤ _ := by
          apply Nat.mul_le_mul_left
          convert hockey k ((s+1)*k) (j+s) using 1 <;> dsimp [Q] <;> congr 1 <;> ring
    apply (h.2 k j).trans
    change _ ≤ U*(A+1)^(k+1)*Q
    rw [pow_succ]
    change _ ≤ U*(V*(A+1))*Q
    calc
      _ ≤ U*V*Q+A*(U*V*Q) := Nat.add_le_add (d0.trans (by nlinarith only [vpos,qpos,Nat.mul_le_mul vpos qpos,Nat.mul_le_mul_left U (Nat.mul_le_mul vpos qpos)])) (Nat.mul_le_mul_left _ sums)
      _ = _ := by ring

theorem solution (T : ℕ → ℕ → ℕ) (A s B e : ℕ) (h : RankedWork T A s B e) (k j : ℕ) :
    T k j ≤ B*(j+s*k+1)^e * (A+1)^k * (j+(s+1)*k).choose k ∧
    ∀ L : ℕ, k ≤ L → j ≤ L →
      T k j * k.factorial ≤ B*((s+1)*L+1)^e * ((A+1)*(s+2))^k * L^k := by
  have bound := envelope T A s B e h k j
  refine ⟨bound,?_⟩
  intro L h1 h2
  have hj : j+s*k+1 ≤ (s+1)*L+1 := by nlinarith [Nat.mul_le_mul_left s h1]
  have hb : j+(s+1)*k ≤ (s+2)*L := by nlinarith [Nat.mul_le_mul_left (s+1) h1]
  have hc : (j+(s+1)*k).choose k*k.factorial ≤ ((s+2)*L)^k := by
    rw [Nat.mul_comm,←Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left hb k)
  calc
    _ ≤ (B*(j+s*k+1)^e*(A+1)^k)*((j+(s+1)*k).choose k*k.factorial) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right k.factorial bound
    _ ≤ (B*((s+1)*L+1)^e*(A+1)^k)*(((s+2)*L)^k) := by gcongr
    _ = _ := by simp only [mul_pow];ring

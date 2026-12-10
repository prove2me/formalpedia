-- Prove2me | solution 1 for StrassenSpectrumObstruction.mat_rank_directSum_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:42:51.172798+00:00
-- url     : https://prove2.me/submissions/5332f027-38a4-4406-9012-4dc11d6a356d

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

namespace DSAux
variable {K : Type} (R : CommRingOps K)

theorem add_zero' (x : K) : R.add x R.zero = x := by rw [R.add_comm, R.zero_add]
theorem mul_zero' (x : K) : R.mul x R.zero = R.zero := by rw [R.mul_comm, R.zero_mul]

theorem ringSum_congr (n : Nat) (f g : Fin n → K) (h : ∀ i, f i = g i) :
    ringSum R n f = ringSum R n g := by
  have : f = g := funext h
  rw [this]

theorem ringSum_zero (n : Nat) : ringSum R n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [ringSum]; rw [ih, R.zero_add]

theorem ringSum_split (g : Nat → K) (a b : Nat) :
    ringSum R (a + b) (fun i => g i.val) =
      R.add (ringSum R a (fun i => g i.val)) (ringSum R b (fun i => g (a + i.val))) := by
  induction b with
  | zero => simp only [ringSum, Nat.add_zero]; rw [add_zero']
  | succ k ih =>
    show R.add (ringSum R (a + k) (fun i => g i.val)) (g (a + k)) = _
    rw [ih]
    show _ = R.add _ (R.add (ringSum R k (fun i => g (a + i.val))) (g (a + k)))
    rw [R.add_assoc]

theorem ringSum_ite (n : Nat) (p : Prop) [Decidable p] (f : Fin n → K) :
    ringSum R n (fun i => if p then f i else R.zero) = if p then ringSum R n f else R.zero := by
  by_cases h : p
  · simp [h]
  · simp only [h, if_false]; exact ringSum_zero R n

end DSAux

open DSAux in
theorem solution {K : Type} (R : CommRingOps K) {m1 n1 m2 n2 r1 r2 : Nat}
    (A : Mat K m1 n1) (B : Mat K m2 n2)
    (hA : HasRankLe R A r1) (hB : HasRankLe R B r2) :
    HasRankLe R (matDirectSum R A B) (r1 + r2) := by
  obtain ⟨U1, V1, h1⟩ := hA
  obtain ⟨U2, V2, h2⟩ := hB
  refine ⟨fun i t =>
      if hi : i.val < m1 then (if ht : t.val < r1 then U1 ⟨i.val, hi⟩ ⟨t.val, ht⟩ else R.zero)
      else (if ht : t.val < r1 then R.zero else U2 ⟨i.val - m1, by omega⟩ ⟨t.val - r1, by omega⟩),
    fun t j =>
      if ht : t.val < r1 then (if hj : j.val < n1 then V1 ⟨t.val, ht⟩ ⟨j.val, hj⟩ else R.zero)
      else (if hj : j.val < n1 then R.zero else V2 ⟨t.val - r1, by omega⟩ ⟨j.val - n1, by omega⟩),
    ?_⟩
  intro i j
  unfold matMul
  let g : Nat → K := fun t =>
    R.mul (if hi : i.val < m1 then (if ht : t < r1 then U1 ⟨i.val, hi⟩ ⟨t, ht⟩ else R.zero)
      else (if ht : t < r1 then R.zero else
        if h : t - r1 < r2 then U2 ⟨i.val - m1, by omega⟩ ⟨t - r1, h⟩ else R.zero))
     (if ht : t < r1 then (if hj : j.val < n1 then V1 ⟨t, ht⟩ ⟨j.val, hj⟩ else R.zero)
      else (if hj : j.val < n1 then R.zero else
        if h : t - r1 < r2 then V2 ⟨t - r1, h⟩ ⟨j.val - n1, by omega⟩ else R.zero))
  have hg : ringSum R (r1 + r2) (fun t => R.mul
      ((fun i t =>
      if hi : i.val < m1 then (if ht : t.val < r1 then U1 ⟨i.val, hi⟩ ⟨t.val, ht⟩ else R.zero)
      else (if ht : t.val < r1 then R.zero else U2 ⟨i.val - m1, by omega⟩ ⟨t.val - r1, by omega⟩)) i t)
      ((fun t j =>
      if ht : t.val < r1 then (if hj : j.val < n1 then V1 ⟨t.val, ht⟩ ⟨j.val, hj⟩ else R.zero)
      else (if hj : j.val < n1 then R.zero else V2 ⟨t.val - r1, by omega⟩ ⟨j.val - n1, by omega⟩)) t j))
      = ringSum R (r1 + r2) (fun t => g t.val) := by
    apply ringSum_congr
    intro t
    have : t.val - r1 < r2 ∨ t.val < r1 := by omega
    simp only [g]
    by_cases ht : t.val < r1
    · simp [ht]
    · have : t.val - r1 < r2 := by omega
      simp [ht, this]
  rw [hg, ringSum_split]
  have e1 : ringSum R r1 (fun k => g k.val) =
      if hi : i.val < m1 then (if hj : j.val < n1 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else R.zero) else R.zero := by
    by_cases hi : i.val < m1
    · by_cases hj : j.val < n1
      · simp only [hi, hj, dif_pos]
        rw [h1]; unfold matMul
        apply ringSum_congr; intro k
        simp [g, hi, hj, k.isLt]
      · simp only [hi, hj, dif_pos, dif_neg, not_false_eq_true]
        have : ∀ k : Fin r1, g k.val = R.zero := by
          intro k; simp [g, hi, hj, k.isLt, mul_zero']
        rw [ringSum_congr R r1 _ (fun _ => R.zero) this, ringSum_zero]
    · simp only [hi, dif_neg, not_false_eq_true]
      have : ∀ k : Fin r1, g k.val = R.zero := by
        intro k; simp [g, hi, k.isLt, R.zero_mul]
      rw [ringSum_congr R r1 _ (fun _ => R.zero) this, ringSum_zero]
  have e2 : ringSum R r2 (fun k => g (r1 + k.val)) =
      if hi : i.val < m1 then R.zero else (if hj : j.val < n1 then R.zero else
        B ⟨i.val - m1, by omega⟩ ⟨j.val - n1, by omega⟩) := by
    by_cases hi : i.val < m1
    · simp only [hi, dif_pos]
      have : ∀ k : Fin r2, g (r1 + k.val) = R.zero := by
        intro k; have hk : ¬ r1 + k.val < r1 := by omega
        simp [g, hi, hk, R.zero_mul]
      rw [ringSum_congr R r2 _ (fun _ => R.zero) this, ringSum_zero]
    · by_cases hj : j.val < n1
      · simp only [hi, hj, dif_pos, dif_neg, not_false_eq_true]
        have : ∀ k : Fin r2, g (r1 + k.val) = R.zero := by
          intro k; have hk : ¬ r1 + k.val < r1 := by omega
          simp [g, hi, hj, hk, mul_zero']
        rw [ringSum_congr R r2 _ (fun _ => R.zero) this, ringSum_zero]
      · simp only [hi, hj, dif_neg, not_false_eq_true]
        rw [h2]; unfold matMul
        apply ringSum_congr; intro k
        have hk : r1 + k.val - r1 = k.val := by omega
        have hk2 : ¬ r1 + k.val < r1 := by omega
        simp [g, hi, hj, k.isLt, hk, hk2]
  rw [e1, e2]
  unfold matDirectSum
  by_cases hi : i.val < m1
  · by_cases hj : j.val < n1
    · simp [hi, hj, add_zero']
    · simp [hi, hj, add_zero']
  · by_cases hj : j.val < n1
    · simp [hi, hj, R.zero_add]
    · simp [hi, hj, R.zero_add]

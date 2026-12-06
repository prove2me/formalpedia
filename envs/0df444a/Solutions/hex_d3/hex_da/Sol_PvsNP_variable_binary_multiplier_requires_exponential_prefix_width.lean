-- Prove2me | solution 1 for PvsNP.variable_binary_multiplier_requires_exponential_prefix_width
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:28:24.728152+00:00
-- url     : https://prove2.me/submissions/fa643310-e5e7-42ce-9724-127e7353ebb8

import Mathlib

namespace PvsNP.AffineTransportVariableSlope

def upperHalf (m p q : ℕ) : Bool := decide (m ≤ (p + q) % (2 * m))

/-- Distinct ascending prefixes exclude different cyclic half intervals. -/
theorem separates_of_lt (m p p' : ℕ) (hlt : p < p') (hp' : p' < 2 * m) :
    ∃ q < 2 * m, upperHalf m p q = false ∧ upperHalf m p' q = true := by
  have hm : 0 < m := by omega
  by_cases hwide : m ≤ p' - p
  · by_cases hp : p = 0
    · refine ⟨0, by omega, ?_, ?_⟩
      · simp [upperHalf, hp, Nat.ne_of_gt hm]
      · have : m ≤ p' := by omega
        simp [upperHalf, Nat.mod_eq_of_lt hp', this]
    · refine ⟨2 * m - p, by omega, ?_, ?_⟩
      · have hsum : p + (2 * m - p) = 2 * m := by omega
        simp [upperHalf, hsum, Nat.ne_of_gt hm]
      · have hsum : p' + (2 * m - p) = 2 * m + (p' - p) := by omega
        have hdiff : p' - p < 2 * m := by omega
        simp [upperHalf, hsum, Nat.mod_eq_of_lt hdiff, hwide]
  · by_cases hsmall : p' ≤ m
    · refine ⟨m - p', by omega, ?_, ?_⟩
      · have hsum : p + (m - p') < m := by omega
        have hsum' : p + (m - p') < 2 * m := by omega
        simp [upperHalf, Nat.mod_eq_of_lt hsum', Nat.not_le.mpr hsum]
      · have hsum : p' + (m - p') = m := by omega
        have hm' : m < 2 * m := by omega
        simp [upperHalf, hsum, Nat.mod_eq_of_lt hm']
    · refine ⟨3 * m - p', by omega, ?_, ?_⟩
      · have hsum : p + (3 * m - p') = 2 * m + (m - (p' - p)) := by omega
        have hdiff : m - (p' - p) < m := by omega
        have hdiff' : m - (p' - p) < 2 * m := by omega
        simp [upperHalf, hsum, Nat.mod_eq_of_lt hdiff', Nat.not_le.mpr hdiff]
      · have hsum : p' + (3 * m - p') = 2 * m + m := by omega
        have hm' : m < 2 * m := by omega
        simp [upperHalf, hsum, Nat.mod_eq_of_lt hm']

/-- Every high block of digits induces a different residual function on the low block. -/
theorem cyclicHalf_residual_injective (m : ℕ) :
    Function.Injective (fun p : Fin (2 * m) => fun q : Fin (2 * m) =>
      upperHalf m p.val q.val) := by
  intro p p' h
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, hq, h₀, h₁⟩ := separates_of_lt m p.val p'.val hlt p'.isLt
    have eq := congrFun h ⟨q, hq⟩
    change upperHalf m p.val q = upperHalf m p'.val q at eq
    simp [h₀, h₁] at eq
  · obtain ⟨q, hq, h₀, h₁⟩ := separates_of_lt m p'.val p.val hlt p.isLt
    have eq := congrFun h ⟨q, hq⟩
    change upperHalf m p.val q = upperHalf m p'.val q at eq
    simp [h₀, h₁] at eq

theorem middleBlock_after_multiply (M p q : ℕ) (hq : q < M) :
    ((M + 1) * (M * p + q) / M) % M = (p + q) % M := by
  have hM : 0 < M := Nat.zero_lt_of_lt hq
  have hsplit : (M + 1) * (M * p + q) = q + M * (p + q + M * p) := by ring
  rw [hsplit, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hq, Nat.zero_add,
    Nat.add_mul_mod_self_left]

/-- Reading the middle block's upper-half bit after multiplication by `2*m+1`
forces a distinct deterministic state for each high block. -/
theorem variableSlope_prefix_width (m : ℕ) {State : Type*} [Fintype State]
    (prefixState : Fin (2 * m) → State) (suffix : State → Fin (2 * m) → Bool)
    (correct : ∀ p q : Fin (2 * m), suffix (prefixState p) q =
      decide (m ≤ ((2 * m + 1) * ((2 * m) * p.val + q.val) / (2 * m)) % (2 * m))) :
    2 * m ≤ Fintype.card State := by
  have hinj : Function.Injective prefixState := by
    intro p p' eq
    apply cyclicHalf_residual_injective m
    funext q
    have hp := correct p q
    have hp' := correct p' q
    rw [middleBlock_after_multiply _ _ _ q.isLt] at hp hp'
    exact hp.symm.trans ((congrArg (fun state => suffix state q) eq).trans hp')
  simpa using Fintype.card_le_of_injective prefixState hinj

theorem testBit_as_middleBlock_upperHalf (x k : ℕ) :
    x.testBit (k + (k + 1)) =
      decide (2 ^ k ≤ (x / (2 * 2 ^ k)) % (2 * 2 ^ k)) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [← hpow, ← Nat.testBit_div_two_pow]
  let z := x / 2 ^ (k + 1)
  have hbit : z.testBit k = (z % 2 ^ (k + 1)).testBit k := by
    rw [Nat.testBit_mod_two_pow]
    simp
  change z.testBit k = decide (2 ^ k ≤ z % 2 ^ (k + 1))
  rw [hbit, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : 2 ^ k ≤ z % 2 ^ (k + 1)
  · have hh : z % 2 ^ (k + 1) / 2 ^ k = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using h
      · rw [← hpow]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
    simp [hh, h]
  · simp [h, Nat.div_eq_of_lt (Nat.lt_of_not_ge h)]

theorem binaryVariableSlope_prefix_width (k : ℕ) {State : Type*} [Fintype State]
    (prefixState : Fin (2 * 2 ^ k) → State)
    (suffix : State → Fin (2 * 2 ^ k) → Bool)
    (correct : ∀ p q : Fin (2 * 2 ^ k), suffix (prefixState p) q =
      ((2 * 2 ^ k + 1) * ((2 * 2 ^ k) * p.val + q.val)).testBit (k + (k + 1))) :
    2 * 2 ^ k ≤ Fintype.card State := by
  apply variableSlope_prefix_width (2 ^ k) prefixState suffix
  intro p q
  rw [correct, testBit_as_middleBlock_upperHalf]

theorem variableSlope_noWrap {M p q : ℕ} (hp : p < M) (hq : q < M) :
    (M + 1) * (M * p + q) < 2 * M ^ 3 := by
  have hm : 0 < M := Nat.zero_lt_of_lt hp
  have hinner : M * p + q < M * M := by
    calc
      M * p + q < M * p + M := by omega
      _ = M * (p + 1) := by ring
      _ ≤ M * M := Nat.mul_le_mul_left _ (by omega)
  calc
    (M + 1) * (M * p + q) < (M + 1) * (M * M) :=
      Nat.mul_lt_mul_of_pos_left hinner (by omega)
    _ ≤ (2 * M) * (M * M) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * M ^ 3 := by ring

end PvsNP.AffineTransportVariableSlope

theorem solution (k : ℕ) {State : Type} [Fintype State]
    (prefixState : Fin (2 * 2 ^ k) → State)
    (suffix : State → Fin (2 * 2 ^ k) → Bool)
    (correct : ∀ p q : Fin (2 * 2 ^ k), suffix (prefixState p) q =
      ((2 * 2 ^ k + 1) * ((2 * 2 ^ k) * p.val + q.val)).testBit (k + (k + 1))) :
    2 * 2 ^ k ≤ Fintype.card State := by
  exact PvsNP.AffineTransportVariableSlope.binaryVariableSlope_prefix_width
    k prefixState suffix correct

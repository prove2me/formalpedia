-- Prove2me | solution 1 for GoldreichAffine.Exponential.Supplement.mod12_anf_structure
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:53:12.133743+00:00
-- url     : https://prove2.me/submissions/7c3ed311-ee99-4261-b6fb-ab2434fd8299

import Definitions.hex_ee.hex_32.Def_GoldreichAffine_Exponential_Supplement_Modular
open MatousekLP.Codes (Word weight)
open GoldreichAffine.Exponential.Supplement

namespace GA8Aux

theorem pascal (a : ℕ → ZMod 2) (j w : ℕ) :
    binomialTransform a (j + 1) w = binomialTransform a j w + binomialTransform a j (w + 1) := by
  unfold binomialTransform
  rw [Finset.sum_range_succ' _ (j + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun h => ((j.choose (h + 1) : ℕ) : ZMod 2) * a (w + (h + 1))) j,
    Finset.sum_range_succ' (fun h => ((j.choose h : ℕ) : ZMod 2) * a (w + h)) j]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right]
  rw [Finset.sum_congr rfl (fun h _ => by rw [show w + (h + 1) = w + 1 + h by omega] :
    ∀ h ∈ Finset.range (j + 1), ((j.choose h : ℕ) : ZMod 2) * a (w + (h + 1)) =
      ((j.choose h : ℕ) : ZMod 2) * a (w + 1 + h))]
  ring

theorem double (a : ℕ → ZMod 2) (k : ℕ)
    (h : ∀ j w, binomialTransform a (j + k) w =
      binomialTransform a j w + binomialTransform a j (w + k)) :
    ∀ j w, binomialTransform a (j + 2 * k) w =
      binomialTransform a j w + binomialTransform a j (w + 2 * k) := by
  intro j w
  rw [show j + 2 * k = j + k + k by ring, h, h, h, show w + k + k = w + 2 * k by ring]
  generalize binomialTransform a j w = x
  generalize binomialTransform a j (w + k) = y
  generalize binomialTransform a j (w + 2 * k) = z
  revert x y z; decide

theorem step2 (a : ℕ → ZMod 2) : ∀ j w, binomialTransform a (j + 2 * 1) w =
    binomialTransform a j w + binomialTransform a j (w + 2 * 1) :=
  double a 1 (fun j w => pascal a j w)

theorem step4 (a : ℕ → ZMod 2) : ∀ j w, binomialTransform a (j + 4) w =
    binomialTransform a j w + binomialTransform a j (w + 4) :=
  double a 2 (step2 a)

theorem step8 (a : ℕ → ZMod 2) : ∀ j w, binomialTransform a (j + 8) w =
    binomialTransform a j w + binomialTransform a j (w + 8) :=
  double a 4 (step4 a)

abbrev L := binomialTransform mod12Sequence

theorem pL (j w : ℕ) : L (j + 1) w = L j w + L j (w + 1) := pascal _ _ _
theorem s4L (j w : ℕ) : L (j + 4) w = L j w + L j (w + 4) := step4 _ _ _
theorem s8L (j w : ℕ) : L (j + 8) w = L j w + L j (w + 8) := step8 _ _ _

theorem seq_period (n : ℕ) : mod12Sequence (n + 12) = mod12Sequence n := by
  simp [mod12Sequence, modSequence, Nat.add_mod_right]

theorem L_period (j w : ℕ) : L j (w + 12) = L j w := by
  unfold L binomialTransform
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [show w + 12 + h = (w + h) + 12 by ring, seq_period]

theorem L_mod (j w : ℕ) : L j w = L j (w % 12) := by
  conv_lhs => rw [← Nat.mod_add_div w 12]
  generalize w / 12 = q
  induction q with
  | zero => simp
  | succ q ih => rw [show w % 12 + 12 * (q + 1) = (w % 12 + 12 * q) + 12 by ring, L_period, ih]

theorem L4 (w : ℕ) : L 4 w = mod12Sequence w + mod12Sequence (w + 4) := by
  rw [show (4 : ℕ) = 0 + 4 from rfl, s4L 0 w]
  simp [L, binomialTransform]

theorem triple (j w : ℕ) : L (j + 4) w + L (j + 4) (w + 4) + L (j + 4) (w + 8) = 0 := by
  induction j generalizing w with
  | zero =>
    simp only [Nat.zero_add, L4]
    rw [show w + 8 + 4 = w + 12 by ring, seq_period, show w + 4 + 4 = w + 8 by ring]
    generalize mod12Sequence w = x
    generalize mod12Sequence (w + 4) = y
    generalize mod12Sequence (w + 8) = z
    revert x y z; decide
  | succ j ih =>
    rw [show j + 1 + 4 = (j + 4) + 1 by ring, pL (j + 4) w, pL (j + 4) (w + 4), pL (j + 4) (w + 8),
      show w + 4 + 1 = w + 1 + 4 by ring, show w + 8 + 1 = w + 1 + 8 by ring]
    have h1 := ih w
    have h2 := ih (w + 1)
    generalize L (j + 4) w = x0 at *
    generalize L (j + 4) (w + 4) = y0 at *
    generalize L (j + 4) (w + 8) = z0 at *
    generalize L (j + 4) (w + 1) = x1 at *
    generalize L (j + 4) (w + 1 + 4) = y1 at *
    generalize L (j + 4) (w + 1 + 8) = z1 at *
    revert x0 y0 z0 x1 y1 z1; decide

theorem clause1a (w j : ℕ) (hj : 4 ≤ j) : L (j + 12) w = L j w := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 4 := ⟨j - 4, by omega⟩
  have ht := triple m w
  rw [show m + 4 + 12 = (m + 4 + 4) + 8 by ring, s8L (m + 4 + 4) w, s4L (m + 4) w, s4L (m + 4) (w + 8),
    show w + 8 + 4 = w + 12 by ring, L_period]
  generalize L (m + 4) w = x at *
  generalize L (m + 4) (w + 4) = y at *
  generalize L (m + 4) (w + 8) = z at *
  revert x y z; decide

theorem clause1b (w j : ℕ) (hj : 4 ≤ j) : L j (w + 4) = L (j + 8) w := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 4 := ⟨j - 4, by omega⟩
  have ht := triple m w
  rw [s8L (m + 4) w]
  generalize L (m + 4) w = x at *
  generalize L (m + 4) (w + 4) = y at *
  generalize L (m + 4) (w + 8) = z at *
  revert x y z; decide

/-- Values of `L i r` for `i ≥ 4`, routed through rows below 12. -/
def g (i r : ℕ) : ZMod 2 := if i < 12 then L i r else L (i - 8) ((r + 4) % 12)

theorem g_eq (i r : ℕ) (hi : 4 ≤ i) : L i r = g i r := by
  unfold g
  split_ifs with h
  · rfl
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 8 := ⟨i - 8, by omega⟩
    rw [Nat.add_sub_cancel, ← L_mod, clause1b r m (by omega)]

theorem table2 : ∀ j < 12, ∀ r < 12, ∃ d < 6, g (j + 4 + d) r ≠ 0 := by decide

theorem table3 : ∀ r < 12, L 4 r ≠ 0 ∨ L 5 r ≠ 0 ∨ L 6 r ≠ 0 := by decide

theorem L_shift (i q w : ℕ) (hi : 4 ≤ i) : L (i + 12 * q) w = L i w := by
  induction q with
  | zero => simp
  | succ q ih => rw [show i + 12 * (q + 1) = (i + 12 * q) + 12 by ring, clause1a _ _ (by omega), ih]

end GA8Aux

open GA8Aux in
theorem solution :
    (∀ w j : ℕ, 4 ≤ j →
      binomialTransform mod12Sequence (j + 12) w = binomialTransform mod12Sequence j w ∧
      binomialTransform mod12Sequence j (w + 4) = binomialTransform mod12Sequence (j + 8) w) ∧
    (∀ w j : ℕ, 4 ≤ j → ∃ i : ℕ, j ≤ i ∧ i ≤ j + 5 ∧ binomialTransform mod12Sequence i w ≠ 0) ∧
    (∀ w : ℕ, binomialTransform mod12Sequence 4 w ≠ 0 ∨
      binomialTransform mod12Sequence 5 w ≠ 0 ∨ binomialTransform mod12Sequence 6 w ≠ 0) := by
  refine ⟨fun w j hj => ⟨clause1a w j hj, clause1b w j hj⟩, ?_, ?_⟩
  · intro w j hj
    obtain ⟨d, hd, hne⟩ := table2 ((j - 4) % 12) (Nat.mod_lt _ (by norm_num)) (w % 12)
      (Nat.mod_lt _ (by norm_num))
    refine ⟨(j - 4) % 12 + 4 + d + 12 * ((j - 4) / 12), by omega, by omega, ?_⟩
    change L _ w ≠ 0
    rw [L_shift _ _ _ (by omega), L_mod, g_eq _ _ (by omega)]
    exact hne
  · intro w
    have := table3 (w % 12) (Nat.mod_lt _ (by norm_num))
    simpa only [L, ← L_mod] using this

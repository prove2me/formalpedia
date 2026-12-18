-- Prove2me | solution 1 for InfoPotentialQIC.theorem_1_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:13:30.404491+00:00
-- url     : https://prove2.me/submissions/eae3787d-e2a7-44bf-b98e-15b4733de1c4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND
import Theorems.hex_15.hex_38.Thm_InfoPotentialQIC_theorem_7_2

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

open InfoPotentialQIC
/-- Yao and Zhou, arXiv:2609.39328v2, Theorem 1.2, p. 4, **corrected**: for all integers
`n, r ≥ 1`, every quantum protocol computing `DISJ_n` with at most `r` messages and worst-case error
at most `1/3` communicates at least `Ω(max{n/r, m})` qubits, where `m ≤ r` is the number of its
nonempty messages. (As printed, with `r` in place of `m`, the claim is false for `r > n`: a
one-message protocol sending `x` uses `n` qubits. For a protocol whose `r` messages are all
nonempty, `m = r` and this is the printed bound.) -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
        ∀ P : PureProtocol (Fin n → Bool) (Fin n → Bool) Bool, P.IsValid →
          P.numMessages ≤ r → P.ComputesWithin (DISJ n) (1 / 3) →
            c * max ((n : ℝ) / r) ((P.steps.sizes.countP (fun q => q ≠ 0) : ℕ) : ℝ) ≤
              (P.QCC : ℝ) := by
  have countP_le_sum : ∀ l : List ℕ, l.countP (fun q => q ≠ 0) ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.countP_cons, List.sum_cons]
      by_cases ha : a = 0
      · rw [if_neg (by simp [ha])]; omega
      · rw [if_pos (by simp [ha])]; omega
  obtain ⟨c1, hc1, h72⟩ := theorem_7_2
  refine ⟨min c1 1, lt_min hc1 one_pos, ?_⟩
  intro n r hn hr P hP hm hc
  have hQ : (QCCr (DISJ n) r (1 / 3) : ℝ) ≤ (P.QCC : ℝ) := by
    have : QCCr (DISJ n) r (1 / 3) ≤ P.QCC := Nat.sInf_le ⟨P, hP, hm, hc, rfl⟩
    exact_mod_cast this
  have h1 : c1 * n / r ≤ (P.QCC : ℝ) := le_trans (h72 n r hn hr) hQ
  have h2 : ((P.steps.sizes.countP (fun q => q ≠ 0) : ℕ) : ℝ) ≤ (P.QCC : ℝ) := by
    have := countP_le_sum P.steps.sizes
    unfold PureProtocol.QCC
    exact_mod_cast this
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hnr : (0 : ℝ) ≤ (n : ℝ) / r := by positivity
  have hcnt : (0 : ℝ) ≤ ((P.steps.sizes.countP (fun q => q ≠ 0) : ℕ) : ℝ) := by positivity
  have hmin1 : min c1 1 ≤ c1 := min_le_left _ _
  have hmin2 : min c1 1 ≤ 1 := min_le_right _ _
  have hmin0 : 0 ≤ min c1 1 := le_of_lt (lt_min hc1 one_pos)
  rcases le_total ((n : ℝ) / r) ((P.steps.sizes.countP (fun q => q ≠ 0) : ℕ) : ℝ) with h | h
  · rw [max_eq_right h]
    calc min c1 1 * ((P.steps.sizes.countP (fun q => q ≠ 0) : ℕ) : ℝ)
        ≤ 1 * ((P.steps.sizes.countP (fun q => q ≠ 0) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hmin2 hcnt
      _ ≤ (P.QCC : ℝ) := by rw [one_mul]; exact h2
  · rw [max_eq_left h]
    calc min c1 1 * ((n : ℝ) / r) ≤ c1 * ((n : ℝ) / r) := mul_le_mul_of_nonneg_right hmin1 hnr
      _ = c1 * n / r := by ring
      _ ≤ (P.QCC : ℝ) := h1

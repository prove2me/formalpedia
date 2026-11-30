-- Prove2me | solution 1 for Family088.window_periodicity
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T08:10:48.024513+00:00
-- url     : https://prove2.me/submissions/c1de263c-815e-415e-bf7f-e0686c64fc05

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-
MIT License

Copyright (c) 2026 Alexander Richard Towell

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Files under source/ retain OpenAI's Apache-2.0 license, included there.
-/

/-! Bounded maximum recurrences: finite windows propagate multiplicative periods.
Alexander Richard Towell, with substantial OpenAI Codex assistance. MIT.
-/
namespace Family088

def step (weight M : ℕ → ℚ) (D n : ℕ) : ℚ :=
  ((List.range D).map fun j => weight (j + 1) * M (n - (j + 1))).foldr max 0

lemma fold_max_scale (xs : List ℚ) (k : ℚ) (hk : 0 ≤ k) :
    (xs.map (k * ·)).foldr max 0 = k * xs.foldr max 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [ih, mul_max_of_nonneg _ _ hk]

theorem recurrence_window_checked (weight M : ℕ → ℚ) (B D P : ℕ) (k : ℚ)
    (hk : 0 ≤ k)
    (hrec : ∀ n, B + D ≤ n → M n = step weight M D n)
    (hwindow : ∀ n, B ≤ n → n < B + D → M (n + P) = k * M n) :
    ∀ n, B ≤ n → M (n + P) = k * M n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hsmall : n < B + D
      · exact hwindow n hn hsmall
      · have hlarge : B + D ≤ n := by omega
        rw [hrec (n + P) (by omega), hrec n hlarge]
        unfold step
        have hmap :
            (List.range D).map (fun j => weight (j + 1) * M (n + P - (j + 1))) =
            ((List.range D).map (fun j => weight (j + 1) * M (n - (j + 1)))).map
              (k * ·) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro j hj
          have hjD : j < D := List.mem_range.mp hj
          have hbase : B ≤ n - (j + 1) := by omega
          have hlt : n - (j + 1) < n := by omega
          have hsub : n + P - (j + 1) = (n - (j + 1)) + P := by omega
          dsimp only [Function.comp_apply]
          rw [hsub, ih (n - (j + 1)) hlt hbase]
          ring
        rw [hmap, fold_max_scale _ _ hk]

#print axioms recurrence_window_checked
end Family088

namespace Family088

def boundedStep (weight M : ℕ → ℚ) (D n : ℕ) : ℚ :=
  ((List.range D).map fun j =>
    if j + 1 ≤ n then weight (j + 1) * M (n - (j + 1)) else 0).foldr max 0

lemma boundedStep_eq_step (weight M : ℕ → ℚ) (D n : ℕ) (hn : D ≤ n) :
    boundedStep weight M D n = step weight M D n := by
  unfold boundedStep step
  congr 1
  apply List.map_congr_left
  intro j hj
  have hjD : j < D := List.mem_range.mp hj
  simp only [if_pos (show j + 1 ≤ n by omega)]

/-- A table satisfying the finite recurrence is forced by the initial values. -/
theorem prefix_agreement (weight M V : ℕ → ℚ) (D N : ℕ)
    (hzero : M 0 = V 0) (hone : M 1 = V 1)
    (hrec : ∀ n, 2 ≤ n → M n = boundedStep weight M D n)
    (htable : ∀ n, 2 ≤ n → n ≤ N → V n = boundedStep weight V D n) :
    ∀ n, n ≤ N → M n = V n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h0 : n = 0
      · simpa [h0] using hzero
      by_cases h1 : n = 1
      · simpa [h1] using hone
      have h2 : 2 ≤ n := by omega
      rw [hrec n h2, htable n h2 hn]
      unfold boundedStep
      congr 1
      apply List.map_congr_left
      intro j hj
      split_ifs with hjn
      · rw [ih (n - (j + 1)) (by omega) (by omega)]
      · rfl

end Family088

theorem solution (weight M : ℕ → ℚ) (B D P : ℕ) (k : ℚ)
    (hk : 0 ≤ k)
    (hrec : ∀ n, B + D ≤ n → M n =
      ((List.range D).map fun j => weight (j + 1) * M (n - (j + 1))).foldr max 0)
    (hwindow : ∀ n, B ≤ n → n < B + D → M (n + P) = k * M n) :
    ∀ n, B ≤ n → M (n + P) = k * M n :=
  Family088.recurrence_window_checked weight M B D P k hk hrec hwindow

-- Prove2me | solution 1 for QDriftCompiler.eq_B12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:18:03.504531+00:00
-- url     : https://prove2.me/submissions/b2091b6c-44f0-4132-80c8-35f510d4e865

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Theorems.hex_30.hex_44.Thm_QDriftCompiler_eq_B10

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

open QDriftCompiler QAlgorithms

lemma qdrift_tail_le (x : ℝ) (hx : 0 ≤ x) :
    ∑' n : ℕ, ENNReal.ofReal (x ^ (n + 2) / (n + 2).factorial) ≤
      ENNReal.ofReal (x ^ 2 / 2 * Real.exp x) := by
  have hs : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have hs2 : HasSum (fun n : ℕ => x ^ 2 / 2 * (x ^ n / n.factorial)) (x ^ 2 / 2 * Real.exp x) :=
    hs.mul_left _
  rw [← hs2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs2.summable]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
  have hf : (2 : ℝ) * n.factorial ≤ (n + 2).factorial := by
    have h1 : (n + 2).factorial = (n + 2) * ((n + 1) * n.factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
    rw [h1]; push_cast
    have : (0 : ℝ) ≤ n.factorial := by positivity
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg (mul_nonneg hn0 hn0) this, mul_nonneg hn0 this]
  have hn : (0 : ℝ) < n.factorial := by positivity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n + 2).factorial)]
  calc x ^ (n + 2) = x ^ 2 / 2 * (x ^ n / n.factorial) * (2 * n.factorial) := by
        field_simp; ring
    _ ≤ x ^ 2 / 2 * (x ^ n / n.factorial) * (n + 2).factorial := by
        gcongr

theorem solution {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : 1 ≤ N) :
    diamondDist (expConj (hamiltonian h Hs) (t / N)) (qdriftChannel h Hs (lam h * t / N)) ≤
      ENNReal.ofReal (2 * lam h ^ 2 * t ^ 2 / (N : ℝ) ^ 2 * Real.exp (2 * lam h * t / N)) := by
  have hlam : 0 ≤ lam h := Finset.sum_nonneg fun j _ => (hh j).le
  have hx : 0 ≤ 2 * lam h * t / N := by positivity
  refine (eq_B10 h Hs hL hh hHerm hnorm t ht N hN).2.2.trans ((qdrift_tail_le _ hx).trans_eq ?_)
  congr 1
  ring

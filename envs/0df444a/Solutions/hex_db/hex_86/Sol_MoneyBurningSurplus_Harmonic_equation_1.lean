-- Prove2me | solution 1 for MoneyBurningSurplus.Harmonic.equation_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:27:15.908898+00:00
-- url     : https://prove2.me/submissions/17a9c37f-d437-4360-98a0-1e3f16c0a642

import Mathlib
import Theorems.hex_a1.hex_2b.Thm_MoneyBurningSurplus_Harmonic_sampled_utility_size_k

namespace MBEq1Aux
open MoneyBurningSurplus.Harmonic Finset

theorem telescope (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, (f k - f (k - 1))) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

theorem welfare_empty {n : ℕ} {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (v : Fin n → O → ℝ) : welfare v ∅ = 0 := by
  unfold welfare
  simp

end MBEq1Aux

open MoneyBurningSurplus.Harmonic Finset MBEq1Aux

theorem solution
    {n : ℕ} (hn : 2 ≤ n) {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (tb : Finset O → O) (htb : IsTieBreak tb)
    (v : Fin n → O → ℝ) (hv : AGT.IsValProfile valuationDomain v)
    : (∑ k ∈ Finset.Icc 1 n, hasmProb n k * sampledUtility tb v k) =
      welfare v Finset.univ / (harmonic n : ℝ) := by
  have hH : (0 : ℝ) < (harmonic n : ℝ) := by
    exact_mod_cast harmonic_pos (by omega)
  have step : ∀ k ∈ Finset.Icc 1 n, hasmProb n k * sampledUtility tb v k =
      (avgWelfare v k - avgWelfare v (k - 1)) / (harmonic n : ℝ) := by
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    rw [sampled_utility_size_k hn tb htb v hv k hk'.1 hk'.2]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    unfold hasmProb
    field_simp
  rw [Finset.sum_congr rfl step, ← Finset.sum_div, telescope (fun k => avgWelfare v k) n]
  congr 1
  unfold avgWelfare
  have hP : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using Finset.powersetCard_self (univ : Finset (Fin n))
  simp [welfare_empty, hP]


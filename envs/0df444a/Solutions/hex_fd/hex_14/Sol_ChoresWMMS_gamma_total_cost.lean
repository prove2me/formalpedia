-- Prove2me | solution 1 for ChoresWMMS.gamma_total_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:26:59.662215+00:00
-- url     : https://prove2.me/submissions/a622ac56-6a58-4f63-98f8-79c39f1b0bc2

import Theorems.hex_ea.hex_48.Thm_ChoresWMMS_gamma_block_cost

namespace ChoresWMMS
namespace GT

open Finset

theorem cost_biUnion_le {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (a : Fin n)
    (R : Finset ℕ) (S : ℕ → Finset (Fin m)) :
    I.cost a (R.biUnion S) ≤ ∑ s ∈ R, I.cost a (S s) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [Instance.cost]
  | insert s R hs ih =>
    rw [biUnion_insert, sum_insert hs]
    unfold Instance.cost at *
    calc ∑ e ∈ S s ∪ R.biUnion S, I.v a e
        ≤ ∑ e ∈ S s, I.v a e + ∑ e ∈ R.biUnion S, I.v a e := by
          rw [← sum_union_inter]
          have : 0 ≤ ∑ e ∈ S s ∩ R.biUnion S, I.v a e := sum_nonneg fun e _ => hv.2 a e
          linarith
      _ ≤ _ := by linarith

end GT
end ChoresWMMS

open ChoresWMMS ChoresWMMS.GT Finset in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (R : ℕ) (hR : R ≤ numGroups I) (L : ℕ → ℕ)
    (hL : ∀ s ∈ Icc 1 R, threshold I s = L s) :
    I.cost a ((Icc 1 R).biUnion fun s => itemInterval (m := m) (L s + 1) (L s + groupSize I s)) ≤
      ∑ s ∈ Icc 1 R, groupTotal I s := by
  refine le_trans (cost_biUnion_le I hI.1 a _ _) (sum_le_sum fun s hs => ?_)
  have hs' := mem_Icc.1 hs
  exact (gamma_block_cost I hI a s hs'.1 (by omega) (L s) (hL s hs)).2.2

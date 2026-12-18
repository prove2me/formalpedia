-- Prove2me | solution 1 for MixedPB.greedy_outcome_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:22:49.946497+00:00
-- url     : https://prove2.me/submissions/6c1244e1-7784-495e-b870-0fc734a552da

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB
namespace GreedyLemma

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem cost_insert (I : Instance n P) (S : Finset P) (p : P) (hp : p ∉ S) :
    costSet I (insert p S) = costSet I S + I.cost p := by
  unfold costSet
  rw [Finset.sum_insert hp, add_comm]

theorem run_feasible (I : Instance n P) (B_G : ℝ) (v : GreedyVariant) {S T : Finset P}
    (h : GreedyRun I B_G v S T) (h0 : costSet I S ≤ B_G) :
    costSet I T ≤ B_G ∧ S ⊆ T := by
  induction h with
  | stop S _ => exact ⟨h0, subset_rfl⟩
  | stop_early S p _ _ _ => exact ⟨h0, subset_rfl⟩
  | step_standard S T p _ hmax _ ih =>
    obtain ⟨⟨hp, hc⟩, -⟩ := hmax
    obtain ⟨h1, h2⟩ := ih (by rw [cost_insert I S p hp]; exact hc)
    exact ⟨h1, (Finset.subset_insert p S).trans h2⟩
  | step_early S T p _ hmax hc _ ih =>
    obtain ⟨h1, h2⟩ := ih (by rw [cost_insert I S p hmax.1]; exact hc)
    exact ⟨h1, (Finset.subset_insert p S).trans h2⟩

end GreedyLemma
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (P₀ Pstar : Finset P)
    (h : IsGreedyOutcome I v B_G P₀ Pstar) (h0 : costSet I P₀ ≤ B_G) :
    costSet I Pstar ≤ B_G ∧ P₀ ⊆ Pstar :=
  MixedPB.GreedyLemma.run_feasible I B_G v h h0

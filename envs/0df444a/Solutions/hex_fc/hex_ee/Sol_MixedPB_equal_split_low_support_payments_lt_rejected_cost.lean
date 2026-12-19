-- Prove2me | solution 1 for MixedPB.equal_split_low_support_payments_lt_rejected_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:25:58.407516+00:00
-- url     : https://prove2.me/submissions/4bbf8f00-c2ee-449a-ba96-f331d465cde8

import Theorems.hex_cb.hex_8d.Thm_MixedPB_greedy_low_support_picks_cost_lt_rejected
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (S₀ P₀ : Finset P)
    (h : IsGreedyOutcome I v B_G S₀ P₀) (h0 : costSet I S₀ ≤ B_G) (p : P) (hp : p ∉ P₀) :
    ∑ i : Fin n, ∑ q ∈ ((P₀ \ S₀).filter fun q => (supporters I q).card < (supporters I p).card)
        ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) < I.cost p := by
  set Low := (P₀ \ S₀).filter fun q => (supporters I q).card < (supporters I p).card
  have hlow := greedy_low_support_picks_cost_lt_rejected I v B_G S₀ P₀ h h0 p hp
  have hswap : ∑ i : Fin n, ∑ q ∈ Low ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ)
      = ∑ q ∈ Low, ((supporters I q).card : ℝ) * (I.cost q / ((supporters I q).card : ℝ)) := by
    have : ∀ i : Fin n, ∑ q ∈ Low ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) =
        ∑ q ∈ Low, if i ∈ supporters I q then I.cost q / ((supporters I q).card : ℝ) else 0 := by
      intro i
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext q; simp [supporters, Finset.mem_inter]
    simp_rw [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hswap]
  refine lt_of_le_of_lt ?_ hlow
  unfold costSet
  apply Finset.sum_le_sum
  intro q _
  rcases Nat.eq_zero_or_pos (supporters I q).card with h0 | hpos
  · rw [h0]; simp [(I.cost_pos q).le]
  · rw [mul_div_cancel₀]; exact_mod_cast hpos.ne'

-- Prove2me | solution 1 for MixedPB.equal_split_payment_le_of_support_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:40:37.137076+00:00
-- url     : https://prove2.me/submissions/932464ce-1a88-41eb-a298-47d95175216c

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (k : ℕ) (hk : 0 < k)
    (hsupp : ∀ q ∈ P₀, k ≤ (supporters I q).card) (i : Fin n) :
    equalSplitPayment I P₀ i ≤ voterSatisfaction I I.cost i P₀ / k := by
  have hsat : voterSatisfaction I I.cost i P₀ = ∑ p ∈ P₀ ∩ I.approvals i, I.cost p := by
    unfold voterSatisfaction
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  rw [hsat, Finset.sum_div]
  unfold equalSplitPayment
  refine Finset.sum_le_sum fun q hq => ?_
  have hq0 : q ∈ P₀ := (Finset.mem_inter.1 hq).1
  have hkq : (k : ℝ) ≤ (supporters I q).card := by exact_mod_cast hsupp q hq0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_le_div_of_nonneg_left (I.cost_pos q).le hk0 hkq

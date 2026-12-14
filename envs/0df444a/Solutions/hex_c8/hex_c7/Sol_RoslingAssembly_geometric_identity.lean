-- Prove2me | solution 1 for RoslingAssembly.geometric_identity
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:36.927593+00:00
-- url     : https://prove2.me/submissions/c45ea749-0258-470a-a45f-79dc83dede4a

import Mathlib
import Definitions.hex_25.hex_f9.Def_RoslingAssembly_Network_B
import Definitions.hex_90.hex_2e.Def_RoslingAssembly_Network_M
import Definitions.hex_2c.hex_c4.Def_RoslingAssembly_Network_h

open RoslingAssembly

private lemma predecessor_lead_time {N : ℕ} (net : Network N) (ℓ : Fin N → ℕ)
    {i k : Fin N} (hk : k ∈ net.B i) : net.M ℓ i ≤ net.M ℓ k := by
  classical
  have hlt : ∀ {a b : Fin N}, Relation.TransGen (fun x y => net.s x = some y) a b → b < a := by
    intro a b h
    induction h with
    | single hs => exact net.s_lt _ _ hs
    | tail _ hs ih => exact lt_trans (net.s_lt _ _ hs) ih
  have hi : i ∉ net.A i := by
    intro h
    exact lt_irrefl i (hlt (Finset.mem_filter.mp h).2)
  have hik : i ∈ net.A k := (Finset.mem_filter.mp hk).2
  have hsub : insert i (net.A i) ⊆ net.A k := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hik
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hik).2.trans (Finset.mem_filter.mp hj).2⟩
  unfold Network.M
  rw [← Finset.sum_insert hi]
  exact (Finset.sum_le_sum_of_subset hsub).trans (Nat.le_add_left _ _)

theorem solution {N : ℕ} (net : Network N) (ℓ : Fin N → ℕ) (H : Fin N → ℝ) (α : ℝ)
    (hα : 0 < α ∧ α < 1) (i : Fin N) :
    ∑ k ∈ net.B i, net.h H k * α ^ ℓ k * (∑ j ∈ Finset.range (net.M ℓ k - net.M ℓ i), α ^ j) *
        α ^ (-((net.M ℓ k : ℤ) - net.M ℓ i)) =
      ∑ k ∈ net.B i, net.h H k * α ^ ℓ k * (α ^ (-((net.M ℓ k : ℤ) - net.M ℓ i)) - 1) / (1 - α) := by
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [← Int.ofNat_sub (predecessor_lead_time net ℓ hk), zpow_neg, zpow_natCast]
  apply (eq_div_iff (sub_ne_zero.mpr hα.2.ne')).2
  rw [mul_right_comm _ _ (1 - α), mul_assoc _ _ (1 - α), geom_sum_mul_neg,
    mul_assoc (net.h H k * α ^ ℓ k), sub_mul, one_mul, mul_inv_cancel₀ (pow_ne_zero _ hα.1.ne')]

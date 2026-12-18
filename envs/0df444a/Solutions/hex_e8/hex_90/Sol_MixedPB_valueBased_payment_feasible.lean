-- Prove2me | solution 1 for MixedPB.valueBased_payment_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:51:05.987493+00:00
-- url     : https://prove2.me/submissions/46b83004-fa4f-4ce1-9a1c-11d2e404750a

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace MixedPB
namespace PayLemma

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Double counting: summing a per-project quantity over each voter's approved
pre-selected projects counts every project once per supporter. -/
theorem sum_voters_approved (I : Instance n P) (P₀ : Finset P) (f : P → ℝ) :
    ∑ i, ∑ p ∈ P₀ ∩ I.approvals i, f p = ∑ p ∈ P₀, ((supporters I p).card : ℝ) * f p := by
  have h1 : ∀ i, ∑ p ∈ P₀ ∩ I.approvals i, f p =
      ∑ p ∈ P₀, if p ∈ I.approvals i then f p else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem card_supp_pos (I : Instance n P) (p : P) : (0 : ℝ) < (supporters I p).card := by
  exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)

end PayLemma
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ)
    (P₀ : Finset P) (vstar : ℝ) :
    PaymentFeasible I P₀ (valueBasedPayment I μ P₀ vstar) := by
  have hval : ∀ p, 0 < projectValue I μ p := by
    intro p
    unfold projectValue
    have := MixedPB.PayLemma.card_supp_pos I p
    have := hμ p
    have := I.cost_pos p
    positivity
  refine ⟨fun i => ?_, ?_⟩
  · unfold valueBasedPayment
    refine Finset.sum_nonneg fun p _ => ?_
    have := hμ p
    have : 0 < max (projectValue I μ p) vstar := lt_max_of_lt_left (hval p)
    positivity
  · unfold valueBasedPayment
    rw [MixedPB.PayLemma.sum_voters_approved]
    unfold costSet
    apply Finset.sum_le_sum
    intro p _
    have hN := MixedPB.PayLemma.card_supp_pos I p
    have hm := hμ p
    have hc := I.cost_pos p
    have hv := hval p
    have hle : projectValue I μ p ≤ max (projectValue I μ p) vstar := le_max_left _ _
    calc ((supporters I p).card : ℝ) * (μ p / max (projectValue I μ p) vstar)
        ≤ ((supporters I p).card : ℝ) * (μ p / projectValue I μ p) := by
          apply mul_le_mul_of_nonneg_left _ hN.le
          exact div_le_div_of_nonneg_left hm.le hv hle
      _ = I.cost p := by
          unfold projectValue
          field_simp

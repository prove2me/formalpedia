-- Prove2me | solution 1 for MixedPB.voter_specific_thresholds_strict_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:23:18.72285+00:00
-- url     : https://prove2.me/submissions/5ac9a349-8aba-4054-81bf-001dd715d03b

import Theorems.hex_9e.hex_05.Thm_MixedPB_rebalancing_full_equalization
import Theorems.hex_9d.hex_2a.Thm_MixedPB_exists_rebalanced
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

namespace MixedPB.StrictVS
open MixedPB

noncomputable def inst : Instance 3 (Fin 2) where
  budget := 10
  approvals := ![{0}, {1}, {1}]
  cost := ![2, 1]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma sup0 : supporters inst 0 = {0} := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {1, 2} := by simp only [supporters, inst]; decide

lemma pv0 : projectValue inst inst.cost 0 = 1 := by
  simp only [projectValue, sup0]; simp [inst]
lemma pv1 : projectValue inst inst.cost 1 = 2 := by
  simp only [projectValue, sup1]
  rw [show ({1, 2} : Finset (Fin 3)).card = 2 from rfl]; simp [inst]

lemma uc1 : upperContour inst inst.cost {0} 1 = ∅ := by
  ext q; simp only [upperContour, Finset.mem_filter, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_and]
  intro hq; subst hq; rw [pv0, pv1]; norm_num

lemma elig_iff (q : Fin 2) : ThresholdEligible inst inst.cost 8 {0} q ↔ q = 1 := by
  constructor
  · intro h; by_contra hq
    have : q = 0 := by fin_cases q <;> simp_all
    subst this; exact h.1 (by simp)
  · intro hq; subst hq
    refine ⟨by decide, ?_⟩
    rw [uc1]; simp [costSet, inst]

lemma appr (i : Fin 3) : inst.approvals i = ![{0}, {1}, {1}] i := rfl

/-- universal Value-Based payments -/
lemma payVB : valueBasedPayment inst inst.cost {0} 2 = ![1, 0, 0] := by
  funext i
  fin_cases i
  · simp only [valueBasedPayment, appr]
    simp [pv0]; norm_num [inst]
  · simp only [valueBasedPayment, appr]; simp
  · simp only [valueBasedPayment, appr]; simp

lemma payVS : (fun i => ∑ q ∈ ({0} : Finset (Fin 2)) ∩ inst.approvals i,
    inst.cost q / max (projectValue inst inst.cost q) (![0, 2, 2] i)) = ![2, 0, 0] := by
  funext i
  fin_cases i
  · simp only [appr]
    simp [pv0]; norm_num [inst]
  · simp only [appr]; simp
  · simp only [appr]; simp

end MixedPB.StrictVS

open MixedPB MixedPB.StrictVS in
theorem solution :
    ∃ (I : Instance 3 (Fin 2)) (pre : Finset (Fin 2)) (B_MES α vstar : ℝ)
      (w b bV : Fin 3 → ℝ) (s sV : ℝ),
      AvailableShare I B_MES pre α ∧ 0 ≤ α ∧
      IsThresholdValue I I.cost B_MES pre vstar ∧
      (∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p) ∧ w i = 0) ∨
        ((∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p ∧
            projectValue I I.cost p = w i) ∧
          ∀ q ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre q →
            projectValue I I.cost q ≤ w i)) ∧
      IsRebalanced I α (valueBasedPayment I I.cost pre vstar) bV ∧
      IsMinimumVoterBudgetShare I (valueBasedPayment I I.cost pre vstar) bV sV ∧
      IsRebalanced I α (fun i => ∑ q ∈ pre ∩ I.approvals i,
        I.cost q / max (projectValue I I.cost q) (w i)) b ∧
      IsMinimumVoterBudgetShare I (fun i => ∑ q ∈ pre ∩ I.approvals i,
        I.cost q / max (projectValue I I.cost q) (w i)) b s ∧
      sV < s := by
  have hα : AvailableShare inst 8 {0} (3 / 5) := by
    simp only [AvailableShare, costSet, Finset.sum_singleton]; norm_num [inst]
  have hαB : (3 / 5 : ℝ) * inst.budget = 6 := by norm_num [inst]
  obtain ⟨bV, hbV⟩ := exists_rebalanced inst (3 / 5) (by norm_num) ![1, 0, 0]
  obtain ⟨b, hb⟩ := exists_rebalanced inst (3 / 5) (by norm_num) ![2, 0, 0]
  have hV := (rebalancing_full_equalization inst (3 / 5) (by norm_num) _ bV
    (by rw [hαB]; intro i; fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num) hbV).2
  have hS := (rebalancing_full_equalization inst (3 / 5) (by norm_num) _ b
    (by rw [hαB]; intro i; fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num) hb).2
  refine ⟨inst, {0}, 8, 3 / 5, 2, ![0, 2, 2], b, bV, _, _, hα, by norm_num, ?_, ?_,
    by rw [payVB]; exact hbV, by rw [payVB]; exact hV, by rw [payVS]; exact hb,
    by rw [payVS]; exact hS, ?_⟩
  · right
    refine ⟨⟨1, (elig_iff 1).2 rfl, pv1⟩, fun q hq => ?_⟩
    rw [(elig_iff q).1 hq, pv1]
  · intro i
    fin_cases i
    · left
      refine ⟨?_, rfl⟩
      rintro ⟨p, hp, hel⟩
      rw [(elig_iff p).1 hel] at hp
      simp [appr] at hp
    · right
      refine ⟨⟨1, by simp [appr], (elig_iff 1).2 rfl, by rw [pv1]; rfl⟩, fun q _ hq => ?_⟩
      rw [(elig_iff q).1 hq, pv1]; rfl
    · right
      refine ⟨⟨1, by simp [appr], (elig_iff 1).2 rfl, by rw [pv1]; rfl⟩, fun q _ hq => ?_⟩
      rw [(elig_iff q).1 hq, pv1]; rfl
  · rw [hαB]
    simp [Fin.sum_univ_three]
    norm_num [inst]

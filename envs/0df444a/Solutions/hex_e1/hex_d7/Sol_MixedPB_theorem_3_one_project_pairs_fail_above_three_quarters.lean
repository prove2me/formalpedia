-- Prove2me | solution 1 for MixedPB.theorem_3_one_project_pairs_fail_above_three_quarters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:35:08.060651+00:00
-- url     : https://prove2.me/submissions/5ebb62db-44ae-43c6-9e36-449366c5dc85

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

namespace MixedPB

namespace T3Pair

/-! Projects (`Fin 3`): `0 = r₀` (cost 1/2, voter 0), `1 = r₁` (cost 1/2, voter 1),
`2 = q` (cost `1+δ`, both voters).  `B = 2`, `B_G = 1`. -/

def A : Fin 2 → Finset (Fin 3) := ![{0, 2}, {1, 2}]

noncomputable def c (δ : ℝ) : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 + δ]

theorem supp_ne (p : Fin 3) : (Finset.univ.filter fun i => p ∈ A i).Nonempty := by
  revert p; decide

noncomputable def I0 (δ : ℝ) (hδ : 0 < δ) : Instance 2 (Fin 3) where
  budget := 2
  approvals := A
  cost := c δ
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp [c] <;> linarith
  support_nonempty := supp_ne

variable (δ : ℝ) (hδ : 0 < δ)

theorem I0_app : (I0 δ hδ).approvals = A := rfl
theorem I0_cost : (I0 δ hδ).cost = c δ := rfl
theorem I0_budget : (I0 δ hδ).budget = 2 := rfl

theorem supp_0 : supporters (I0 δ hδ) 0 = {0} := by rw [supporters, I0_app]; decide
theorem supp_1 : supporters (I0 δ hδ) 1 = {1} := by rw [supporters, I0_app]; decide
theorem supp_2 : supporters (I0 δ hδ) 2 = {0, 1} := by rw [supporters, I0_app]; decide

def pre : Finset (Fin 3) := {0, 1}

theorem costSet_pre : costSet (I0 δ hδ) pre = 1 := by
  simp [costSet, pre, I0_cost, c]; norm_num

theorem greedy : IsGreedyOutcome (I0 δ hδ) .standard 1 ∅ pre := by
  have hq : ∀ S : Finset (Fin 3), ¬ AffordableAt (I0 δ hδ) 1 S 2 := by
    intro S h
    have h2 := h.2
    have hS : 0 ≤ costSet (I0 δ hδ) S := Finset.sum_nonneg fun p _ => ((I0 δ hδ).cost_pos p).le
    simp only [I0_cost, c] at h2
    simp at h2
    linarith
  have hmax : ∀ (S : Finset (Fin 3)) (p : Fin 3), p ≠ 2 → AffordableAt (I0 δ hδ) 1 S p →
      MaxSupportAffordable (I0 δ hδ) 1 S p := by
    intro S p hp2 hp
    refine ⟨hp, fun q hq' => ?_⟩
    have hq2 : q ≠ 2 := fun h => hq S (h ▸ hq')
    have h1 : ∀ r : Fin 3, r ≠ 2 → (supporters (I0 δ hδ) r).card = 1 := by
      intro r hr; fin_cases r
      · exact (congrArg Finset.card (supp_0 δ hδ)).trans rfl
      · exact (congrArg Finset.card (supp_1 δ hδ)).trans rfl
      · exact absurd rfl hr
    rw [h1 q hq2, h1 p hp2]
  refine GreedyRun.step_standard _ _ 0 rfl (hmax _ 0 (by decide)
    ⟨by simp, by simp [costSet, I0_cost, c]; norm_num⟩) ?_
  have e1 : insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} := by decide
  rw [e1]
  refine GreedyRun.step_standard _ _ 1 rfl (hmax _ 1 (by decide)
    ⟨by decide, by simp [costSet, I0_cost, c]; norm_num⟩) ?_
  have e2 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = pre := by decide
  rw [e2]
  apply GreedyRun.stop
  intro p hp
  rw [costSet_pre]
  fin_cases p
  · exact absurd (by decide) hp
  · exact absurd (by decide) hp
  · simp [I0_cost, c]; linarith

noncomputable def πv : Fin 2 → ℝ := ![1 / 2, 1 / 2]
noncomputable def b0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem π0_val : equalSplitPayment (I0 δ hδ) pre = πv := by
  funext i
  unfold equalSplitPayment
  rw [I0_app]
  fin_cases i
  · have : pre ∩ A 0 = {0} := by decide
    simp only [Fin.zero_eta, Fin.isValue]; rw [this, Finset.sum_singleton, supp_0]
    simp [I0_cost, c, πv]
  · have : pre ∩ A 1 = {1} := by decide
    simp only [Fin.mk_one, Fin.isValue]; rw [this, Finset.sum_singleton, supp_1]
    simp [I0_cost, c, πv]

theorem water : IsRebalanced (I0 δ hδ) (1 / 2) (equalSplitPayment (I0 δ hδ) pre) b0 ∧
    IsMinimumEndowment (equalSplitPayment (I0 δ hδ) pre) b0 1 := by
  apply rebalancing_water_filling_is_optimal (I0 δ hδ) (1 / 2) _ b0 1
  · intro i; rw [π0_val]; fin_cases i <;> simp [b0, πv] <;> norm_num
  · rw [I0_budget]; simp [b0, Fin.sum_univ_succ]; norm_num
  · exact ⟨0, by rw [π0_val]; simp [πv]; norm_num⟩

theorem profile : IsPreallocationProfile (I0 δ hδ) pre (1 / 2)
    (equalSplitPayment (I0 δ hδ) pre) b0 := by
  refine ⟨by norm_num, ⟨fun i => ?_, ?_⟩, (water δ hδ).1⟩
  · rw [π0_val]; fin_cases i <;> simp [πv]
  · rw [π0_val, costSet_pre]; simp [πv, Fin.sum_univ_succ]; norm_num

theorem minshare : IsMinimumVoterBudgetShare (I0 δ hδ) (equalSplitPayment (I0 δ hδ) pre) b0 1 :=
  ⟨1, (water δ hδ).2, by rw [I0_budget]; norm_num⟩

/-- MES stops immediately: `q` costs `1 + δ` but its supporters hold only `1`. -/
theorem mes : IsCostMESOutcome (I0 δ hδ) pre b0 pre := by
  refine ⟨⟨pre, b0⟩, MESRun.refl _, ?_, rfl⟩
  intro p hp
  have hp' : p = 2 := by
    simp only [pre] at hp
    fin_cases p <;> simp_all
  subst hp'
  unfold SupporterFunds
  rw [supp_2, Finset.sum_pair (by decide)]
  simp [b0, I0_cost, c]
  linarith

theorem violation (θ : ℝ) (hθ : 3 / 2 + δ ≤ 2 * θ) (i : Fin 2) :
    ¬ (1 * θ * (((Finset.univ : Finset (Fin 2))).card : ℝ) * (I0 δ hδ).budget / (2 : ℕ) <
      costSatisfaction (I0 δ hδ) i pre + (I0 δ hδ).cost 2) := by
  have hc : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  rw [hc, I0_budget]
  unfold costSatisfaction
  rw [I0_app]
  fin_cases i
  · have : pre ∩ A 0 = {0} := by decide
    simp only [Fin.zero_eta, Fin.isValue]; rw [this]
    simp [costSet, I0_cost, c]; linarith
  · have : pre ∩ A 1 = {1} := by decide
    simp only [Fin.mk_one, Fin.isValue]; rw [this]
    simp [costSet, I0_cost, c]; linarith

theorem hq : (2 : Fin 3) ∈ commonApproved (I0 δ hδ) Finset.univ \ pre := by
  rw [commonApproved, I0_app]; decide

end T3Pair

end MixedPB

open MixedPB in
theorem solution (θ : ℝ) (hθ : 3 / 4 < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ 2)
      (q : P) (hq : q ∈ commonApproved I N' \ Pstar),
      ∃ i ∈ N', αE * θ * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + I.cost q) := by
  intro h
  set δ : ℝ := min 1 (2 * θ - 3 / 2) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ2 : δ ≤ 2 * θ - 3 / 2 := min_le_right _ _
  obtain ⟨i, _, hlt⟩ := h (T3Pair.I0 δ hδ) .standard 1 (by norm_num) T3Pair.pre T3Pair.pre
    (1 / 2) 1 (equalSplitPayment (T3Pair.I0 δ hδ) T3Pair.pre) T3Pair.b0 (T3Pair.greedy δ hδ) rfl
    (T3Pair.profile δ hδ) (T3Pair.minshare δ hδ) (T3Pair.mes δ hδ) Finset.univ ⟨0, by simp⟩
    (by decide) 2 (T3Pair.hq δ hδ)
  exact T3Pair.violation δ hδ θ (by linarith) i hlt

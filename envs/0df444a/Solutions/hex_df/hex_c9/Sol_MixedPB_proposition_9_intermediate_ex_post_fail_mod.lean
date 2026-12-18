-- Prove2me | solution 1 for MixedPB.proposition_9_intermediate_ex_post_fail_mod
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:15:38.146835+00:00
-- url     : https://prove2.me/submissions/028d693c-7a63-4c16-bb63-075583f3836c

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_0e.hex_11.Def_MixedPB_Prop9Data

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace MSProp9

attribute [local instance] Classical.propDecidable

theorem mem_app (i : Fin 100) (p : Prop9Project) :
    p ∈ prop9Approvals i ↔ (p = .p0 ∨ p = .p1 ∨ p = .singleton i) := by
  unfold prop9Approvals
  rw [Finset.mem_filter]
  cases p with
  | p0 => simp
  | p1 => simp
  | singleton j => simp [eq_comm]

theorem mem_pre (p : Prop9Project) : p ∈ prop9Preselected ↔ p ≠ .p1 := by
  unfold prop9Preselected
  rw [Finset.mem_filter]
  cases p <;> simp

theorem cost_pos (p : Prop9Project) : 0 < prop9Cost p := by
  cases p <;> simp [prop9Cost]

def I9 : Instance 100 Prop9Project where
  budget := 10000
  approvals := prop9Approvals
  cost := prop9Cost
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := cost_pos
  support_nonempty := fun p => by
    cases p with
    | p0 => exact ⟨0, by rw [Finset.mem_filter, mem_app]; simp⟩
    | p1 => exact ⟨0, by rw [Finset.mem_filter, mem_app]; simp⟩
    | singleton j => exact ⟨j, by rw [Finset.mem_filter, mem_app]; simp⟩

theorem supp_p0 : supporters I9 .p0 = Finset.univ := by
  ext i; simp only [supporters, Finset.mem_filter]; show _ ∧ _ ∈ prop9Approvals i ↔ _
  rw [mem_app]; simp

theorem supp_p1 : supporters I9 .p1 = Finset.univ := by
  ext i; simp only [supporters, Finset.mem_filter]; show _ ∧ _ ∈ prop9Approvals i ↔ _
  rw [mem_app]; simp

theorem supp_s (j : Fin 100) : supporters I9 (.singleton j) = {j} := by
  ext i; simp only [supporters, Finset.mem_filter]; show _ ∧ _ ∈ prop9Approvals i ↔ _
  rw [mem_app]; simp [eq_comm]

theorem pre_eq : prop9Preselected = insert .p0 (Finset.univ.image Prop9Project.singleton) := by
  ext p; rw [mem_pre]; cases p <;> simp

theorem singleton_inj : Function.Injective Prop9Project.singleton := by
  intro a b h; cases h; rfl

theorem costSet_pre : costSet I9 prop9Preselected = 10000 := by
  rw [pre_eq, costSet, Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h => singleton_inj h)]
  show prop9Cost .p0 + ∑ x : Fin 100, prop9Cost (.singleton x) = 10000
  simp [prop9Cost]; norm_num

theorem pre_inter (i : Fin 100) :
    prop9Preselected ∩ I9.approvals i = insert .p0 {.singleton i} := by
  ext p; rw [Finset.mem_inter, mem_pre]; show _ ∧ p ∈ prop9Approvals i ↔ _
  rw [mem_app]; cases p <;> simp [eq_comm]

theorem sat_pre (i : Fin 100) : costSatisfaction I9 i prop9Preselected = 5050 := by
  rw [costSatisfaction, pre_inter, costSet, Finset.sum_insert (by simp), Finset.sum_singleton]
  show prop9Cost .p0 + prop9Cost (.singleton i) = 5050
  simp [prop9Cost]; norm_num

theorem value_p0 : projectValue I9 I9.cost .p0 = 100 := by
  rw [projectValue, supp_p0]; show (Finset.univ : Finset (Fin 100)).card * prop9Cost .p0 / prop9Cost .p0 = 100
  simp [prop9Cost]

theorem value_p1 : projectValue I9 I9.cost .p1 = 100 := by
  rw [projectValue, supp_p1]; show (Finset.univ : Finset (Fin 100)).card * prop9Cost .p1 / prop9Cost .p1 = 100
  simp [prop9Cost]

theorem value_s (j : Fin 100) : projectValue I9 I9.cost (.singleton j) = 1 := by
  rw [projectValue, supp_s]; show (({j} : Finset (Fin 100)).card : ℝ) * prop9Cost (.singleton j) / prop9Cost (.singleton j) = 1
  simp [prop9Cost]

theorem threshold : IsThresholdValue I9 I9.cost 10000 prop9Preselected 0 := by
  left
  refine ⟨?_, rfl⟩
  rintro ⟨q, hq, hc⟩
  rw [mem_pre, not_not] at hq
  subst hq
  have hp0 : Prop9Project.p0 ∈ upperContour I9 I9.cost prop9Preselected .p1 := by
    rw [upperContour, Finset.mem_filter, mem_pre, value_p0, value_p1]; simp
  have := Finset.single_le_sum (f := I9.cost) (fun p _ => (I9.cost_pos p).le) hp0
  have hc1 : I9.cost .p1 = 5100 := rfl
  have hc0 : I9.cost .p0 = 5000 := rfl
  unfold costSet at hc
  linarith

def π9 : Fin 100 → ℝ := valueBasedPayment I9 I9.cost prop9Preselected 0

theorem π9_val (i : Fin 100) : π9 i = 100 := by
  unfold π9 valueBasedPayment
  rw [pre_inter, Finset.sum_insert (by simp), Finset.sum_singleton, value_p0, value_s]
  show prop9Cost .p0 / max 100 0 + prop9Cost (.singleton i) / max 1 0 = 100
  simp [prop9Cost]; norm_num

theorem vb : IsValueBasedPayment I9 I9.cost 10000 prop9Preselected π9 0 :=
  ⟨I9.cost_pos, threshold, rfl⟩

theorem rebalanced_of_const (α L : ℝ) (π b : Fin 100 → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = α * I9.budget) (hL : ∀ i, π i + b i = L) :
    IsRebalanced I9 α π b := by
  refine ⟨⟨hb, hsum⟩, L, ⟨fun i => (hL i).ge, ⟨0, hL _⟩⟩, ?_⟩
  intro b' L' hb' hL'
  have h1 : ∑ _i : Fin 100, L' ≤ ∑ i : Fin 100, (π i + b' i) :=
    Finset.sum_le_sum fun i _ => hL'.1 i
  have h2 : ∑ i : Fin 100, (π i + b' i) = ∑ i : Fin 100, (π i + b i) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hb'.2, hsum]
  rw [h2, Finset.sum_congr rfl (fun i _ => hL i)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

theorem feasible : PaymentFeasible I9 prop9Preselected π9 := by
  refine ⟨fun i => by rw [π9_val]; norm_num, ?_⟩
  rw [costSet_pre, Finset.sum_congr rfl (fun i _ => π9_val i)]
  simp; norm_num

def b10 : Fin 100 → ℝ := fun _ => 10

theorem rebal10 : IsRebalanced I9 (IncreasedShare I9 0 1000 1) π9 b10 := by
  apply rebalanced_of_const _ 110
  · intro i; simp [b10]
  · simp [b10, IncreasedShare, I9]; norm_num
  · intro i; rw [π9_val]; simp [b10]; norm_num

theorem minshare10 : IsMinimumVoterBudgetShare I9 π9 b10 (11 / 10) := by
  refine ⟨110, ⟨fun i => ?_, ⟨0, ?_⟩⟩, ?_⟩
  · rw [π9_val]; simp [b10]; norm_num
  · rw [π9_val]; simp [b10]; norm_num
  · show (11 / 10 : ℝ) = 110 * ((100 : ℕ) : ℝ) / 10000; norm_num

theorem mes10 : IsCostMESOutcome I9 prop9Preselected b10 prop9Preselected := by
  refine ⟨⟨prop9Preselected, b10⟩, MESRun.refl _, ?_, rfl⟩
  intro p hp
  rw [mem_pre, not_not] at hp
  subst hp
  unfold SupporterFunds
  rw [supp_p1]
  show ∑ _i : Fin 100, (10 : ℝ) < prop9Cost .p1
  simp [prop9Cost]; norm_num

theorem not_ejr : ¬ EJRPlus I9 (11 / 10) prop9Preselected := by
  intro h
  have hp1 : Prop9Project.p1 ∈ commonApproved I9 Finset.univ \ prop9Preselected := by
    rw [Finset.mem_sdiff, mem_pre, commonApproved, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun i _ => ?_⟩, by simp⟩
    show _ ∈ prop9Approvals i
    rw [mem_app]; simp
  obtain ⟨i, -, hlt⟩ := h Finset.univ ⟨0, Finset.mem_univ _⟩ _ hp1
  rw [sat_pre] at hlt
  have : I9.cost .p1 = 5100 := rfl
  rw [this, Finset.card_univ, Fintype.card_fin] at hlt
  have hB : I9.budget = 10000 := rfl
  rw [hB] at hlt
  norm_num at hlt

def bP : Fin 100 → ℝ := fun i => (fun _ => (0 : ℝ)) i + ((1 : ℕ) : ℝ) * 1000 / (100 : ℕ)

theorem bP_eq : bP = b10 := by funext i; simp [bP, b10]; norm_num

theorem profile0 : IsPreallocationProfile I9 prop9Preselected 0 π9 (fun _ => 0) := by
  refine ⟨le_rfl, feasible, ?_⟩
  apply rebalanced_of_const _ 100
  · intro i; simp
  · simp
  · intro i; rw [π9_val]; simp

end MSProp9

end MixedPB

open MixedPB MixedPB.MSProp9 in
attribute [local instance] Classical.propDecidable in
theorem solution :
    ∃ (I : Instance 100 Prop9Project)
      (πI bI π0 b0 bP : Fin 100 → ℝ),
      I.budget = 10000 ∧ I.cost = prop9Cost ∧ I.approvals = prop9Approvals ∧
      costSet I prop9Preselected = 10000 ∧
      IsValueBasedPayment I I.cost 10000 prop9Preselected πI 0 ∧
      IsIntermediateIncrease I prop9Preselected 0 1000 1 πI bI ∧
      IsMinimumVoterBudgetShare I πI bI (11 / 10) ∧
      IsCostMESOutcome I prop9Preselected bI prop9Preselected ∧
      ¬ EJRPlus I (11 / 10) prop9Preselected ∧
      IsValueBasedPayment I I.cost 10000 prop9Preselected π0 0 ∧
      IsExPostIncrease I prop9Preselected 0 1000 1 π0 b0 bP ∧
      IsMinimumVoterBudgetShare I π0 bP (11 / 10) ∧
      IsCostMESOutcome I prop9Preselected bP prop9Preselected ∧
      ¬ EJRPlus I (11 / 10) prop9Preselected := by
  refine ⟨I9, π9, b10, π9, fun _ => 0, MSProp9.bP, rfl, rfl, rfl, costSet_pre, vb,
    ⟨feasible, rebal10⟩, minshare10, mes10, not_ejr, vb, ⟨profile0, rfl⟩, ?_, ?_, not_ejr⟩
  · rw [bP_eq]; exact minshare10
  · rw [bP_eq]; exact mes10

-- Prove2me | solution 1 for MixedPB.theorem_3_one_project_fails_above_two_thirds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:16:38.064306+00:00
-- url     : https://prove2.me/submissions/ad981e1e-0e42-4c54-a5b1-8571f6555ac1

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

namespace MixedPB

namespace T3One

/-! Projects (`Fin 3`): `0 = r` (cost 1, voter 0 only), `1 = p` (cost `1+δ`, voters 1,2),
`2 = q` (cost `1+δ`, voters 0,1,2).  Voter 3 approves nothing.  `B = 4`, `B_G = 1`. -/

def A : Fin 4 → Finset (Fin 3) := ![{0, 2}, {1, 2}, {1, 2}, ∅]

noncomputable def c (δ : ℝ) : Fin 3 → ℝ := ![1, 1 + δ, 1 + δ]

theorem supp_ne (p : Fin 3) : (Finset.univ.filter fun i => p ∈ A i).Nonempty := by
  revert p; decide

noncomputable def I0 (δ : ℝ) (hδ : 0 < δ) : Instance 4 (Fin 3) where
  budget := 4
  approvals := A
  cost := c δ
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp [c] <;> linarith
  support_nonempty := supp_ne

variable (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)

theorem I0_app : (I0 δ hδ).approvals = A := rfl
theorem I0_cost : (I0 δ hδ).cost = c δ := rfl
theorem I0_budget : (I0 δ hδ).budget = 4 := rfl

theorem supp_0 : supporters (I0 δ hδ) 0 = {0} := by rw [supporters, I0_app]; decide
theorem supp_1 : supporters (I0 δ hδ) 1 = {1, 2} := by rw [supporters, I0_app]; decide
theorem supp_2 : supporters (I0 δ hδ) 2 = {0, 1, 2} := by rw [supporters, I0_app]; decide

def pre : Finset (Fin 3) := {0}
def fin : Finset (Fin 3) := {0, 1}

theorem costSet_pre : costSet (I0 δ hδ) pre = 1 := by simp [costSet, pre, I0_cost, c]

include hδ1 in
/-- Standard Greedy with `B_G = 1`: only `r` fits. -/
theorem greedy : IsGreedyOutcome (I0 δ hδ) .standard 1 ∅ pre := by
  have hfit : ∀ q : Fin 3, AffordableAt (I0 δ hδ) 1 ∅ q → q = 0 := by
    intro q hq
    have h2 := hq.2
    simp only [costSet, Finset.sum_empty, zero_add, I0_cost] at h2
    fin_cases q
    · rfl
    · simp [c] at h2; linarith
    · simp [c] at h2; linarith
  refine GreedyRun.step_standard _ _ 0 rfl ⟨⟨by simp, by simp [costSet, I0_cost, c]⟩,
    fun q hq => by rw [hfit q hq]⟩ ?_
  have h1 : insert (0 : Fin 3) (∅ : Finset (Fin 3)) = pre := by decide
  rw [h1]
  apply GreedyRun.stop
  intro p hp
  rw [costSet_pre]
  fin_cases p
  · exact absurd (by decide) hp
  · simp [I0_cost, c]; linarith
  · simp [I0_cost, c]; linarith

noncomputable def πv : Fin 4 → ℝ := ![1, 0, 0, 0]
noncomputable def b0 : Fin 4 → ℝ := ![0, 1, 1, 1]

theorem π0_val : equalSplitPayment (I0 δ hδ) pre = πv := by
  funext i
  unfold equalSplitPayment
  rw [I0_app]
  fin_cases i
  · have : pre ∩ A 0 = {0} := by decide
    simp only [Fin.zero_eta, Fin.isValue]; rw [this, Finset.sum_singleton, supp_0]
    simp [I0_cost, c, πv]
  · have : pre ∩ A 1 = ∅ := by decide
    simp only [Fin.mk_one, Fin.isValue]; rw [this]; simp [πv]
  · have : pre ∩ A 2 = ∅ := by decide
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this]; simp [πv]
  · have : pre ∩ A 3 = ∅ := by decide
    simp only [Fin.reduceFinMk, Fin.isValue]; rw [this]; simp [πv]

theorem water : IsRebalanced (I0 δ hδ) (3 / 4) (equalSplitPayment (I0 δ hδ) pre) b0 ∧
    IsMinimumEndowment (equalSplitPayment (I0 δ hδ) pre) b0 1 := by
  apply rebalancing_water_filling_is_optimal (I0 δ hδ) (3 / 4) _ b0 1
  · intro i; rw [π0_val]; fin_cases i <;> simp [b0, πv]
  · rw [I0_budget]; simp [b0, Fin.sum_univ_succ]; norm_num
  · exact ⟨1, by rw [π0_val]; simp [πv]⟩

theorem profile : IsPreallocationProfile (I0 δ hδ) pre (3 / 4)
    (equalSplitPayment (I0 δ hδ) pre) b0 := by
  refine ⟨by norm_num, ⟨fun i => ?_, ?_⟩, (water δ hδ).1⟩
  · rw [π0_val]; fin_cases i <;> simp [πv]
  · rw [π0_val, costSet_pre]; simp [πv, Fin.sum_univ_succ]

theorem minshare : IsMinimumVoterBudgetShare (I0 δ hδ) (equalSplitPayment (I0 δ hδ) pre) b0 1 :=
  ⟨1, (water δ hδ).2, by rw [I0_budget]; norm_num⟩

/-! MES buys `p` at rate `1/2`; `q` is tied at rate `1/2` and becomes unaffordable. -/

noncomputable def r1 : Fin 4 → ℝ := ![0, (1 - δ) / 2, (1 - δ) / 2, 1]

noncomputable def s0 : MESState 4 (Fin 3) := ⟨pre, b0⟩
noncomputable def s1 : MESState 4 (Fin 3) := ⟨fin, r1 δ⟩

theorem b0_0 : b0 0 = 0 := rfl
theorem b0_1 : b0 1 = 1 := rfl
theorem b0_2 : b0 2 = 1 := rfl

theorem rate_ge (q : Fin 3) (hq : q = 1 ∨ q = 2) (σ : ℝ)
    (h : MESRate (I0 δ hδ) (I0 δ hδ).cost s0 q σ) : 1 / 2 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  by_contra hlt; push Not at hlt
  have hcq : (I0 δ hδ).cost q = 1 + δ := by rcases hq with rfl | rfl <;> rfl
  rw [hcq] at hsum
  rcases hq with rfl | rfl
  · rw [supp_1] at hsum
    simp only [s0] at hsum
    rw [Finset.sum_pair (by decide), b0_1, b0_2] at hsum
    have h2 := min_le_right (1 : ℝ) (σ * (1 + δ))
    nlinarith
  · rw [supp_2] at hsum
    simp only [s0] at hsum
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), b0_0, b0_1, b0_2] at hsum
    have h1 := min_le_left (0 : ℝ) (σ * (1 + δ))
    have h2 := min_le_right (1 : ℝ) (σ * (1 + δ))
    nlinarith

include hδ1 in
theorem rate_p : MESRate (I0 δ hδ) (I0 δ hδ).cost s0 1 (1 / 2) := by
  refine ⟨by norm_num, ?_⟩
  rw [supp_1]
  simp only [s0]
  rw [Finset.sum_pair (by decide), b0_1, b0_2]
  simp only [I0_cost, c]
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [min_eq_right (by linarith : (1 / 2 : ℝ) * (1 + δ) ≤ 1)]
  ring

include hδ1 in
theorem select1 : MESSelects (I0 δ hδ) (I0 δ hδ).cost s0 1 (1 / 2) := by
  refine ⟨⟨by decide, ?_⟩, ⟨rate_p δ hδ hδ1, fun σ hσ => rate_ge δ hδ 1 (Or.inl rfl) σ hσ⟩, ?_⟩
  · unfold SupporterFunds; rw [supp_1]; simp only [s0]
    rw [Finset.sum_pair (by decide), b0_1, b0_2]
    simp only [I0_cost, c, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  · intro q σ hq hσ
    have hq1 := hq.1
    simp only [s0] at hq1
    fin_cases q
    · exact absurd (by decide) hq1
    · exact rate_ge δ hδ 1 (Or.inl rfl) σ hσ.1
    · exact rate_ge δ hδ 2 (Or.inr rfl) σ hσ.1

include hδ1 in
theorem next1 : s1 δ = mesNext (I0 δ hδ) (I0 δ hδ).cost s0 1 (1 / 2) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨by decide, ?_⟩
  funext i
  rw [supp_1]
  have hm : min (1 : ℝ) (1 / 2 * c δ 1) = (1 + δ) / 2 := by
    simp only [c, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [min_eq_right (by linarith)]; ring
  fin_cases i
  · simp [r1, b0]
  · simp only [r1, b0, I0_cost]; simp only [Fin.mk_one, Fin.isValue, Finset.mem_insert,
      Finset.mem_singleton, true_or, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hm]; ring
  · simp only [r1, b0, I0_cost]; simp only [Fin.reduceFinMk, Fin.isValue, Finset.mem_insert,
      Finset.mem_singleton, or_true, ↓reduceIte]
    simp only [Matrix.cons_val, Fin.isValue]
    rw [hm]; ring
  · simp [r1, b0]

theorem terminal : MESTerminal (I0 δ hδ) (s1 δ) := by
  intro p hp
  have hp' : p = 2 := by
    simp only [s1, fin] at hp
    fin_cases p <;> simp_all
  subst hp'
  unfold SupporterFunds
  rw [supp_2]
  simp only [s1]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [r1, I0_cost, c]
  linarith

include hδ1 in
theorem mes : IsCostMESOutcome (I0 δ hδ) pre b0 fin :=
  ⟨s1 δ, MESRun.step s0 (s1 δ) (s1 δ) 1 (1 / 2) (select1 δ hδ hδ1) (next1 δ hδ hδ1)
    (MESRun.refl _), terminal δ hδ, rfl⟩

theorem not_ejr (θ : ℝ) (hθ : 2 + 2 * δ ≤ 3 * θ) :
    ¬ EJRPlusK (I0 δ hδ) (1 * θ) 1 fin := by
  intro h
  obtain ⟨i, hi, hlt⟩ := h {0, 1, 2} ⟨0, by simp⟩ {2}
    (by rw [commonApproved, I0_app]; decide) rfl
  have hQc : costSet (I0 δ hδ) {2} = 1 + δ := by simp [costSet, I0_cost, c]
  have hc : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  rw [hQc, hc, I0_budget] at hlt
  unfold costSatisfaction at hlt
  rw [I0_app] at hlt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have : fin ∩ A 0 = {0} := by decide
    rw [this] at hlt; simp [costSet, I0_cost, c] at hlt; linarith
  · have : fin ∩ A 1 = {1} := by decide
    rw [this] at hlt; simp [costSet, I0_cost, c] at hlt; linarith
  · have : fin ∩ A 2 = {1} := by decide
    rw [this] at hlt; simp [costSet, I0_cost, c] at hlt; linarith

end T3One

end MixedPB

open MixedPB in
theorem solution (θ : ℝ) (hθ : 2 / 3 < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRPlusK I (αE * θ) 1 Pstar) := by
  intro h
  set δ : ℝ := min (1 / 2) ((3 * θ - 2) / 2) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ (3 * θ - 2) / 2 := min_le_right _ _
  exact T3One.not_ejr δ hδ θ (by linarith)
    (h (T3One.I0 δ hδ) .standard 1 (by norm_num) T3One.pre T3One.fin (3 / 4) 1
      (equalSplitPayment (T3One.I0 δ hδ) T3One.pre) T3One.b0 (T3One.greedy δ hδ hδ1) rfl
      (T3One.profile δ hδ) (T3One.minshare δ hδ) (T3One.mes δ hδ hδ1))

-- Prove2me | solution 1 for MixedPB.greedy_greedy_half_split_welfare_arbitrarily_bad
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:43:11.962156+00:00
-- url     : https://prove2.me/submissions/62761de2-ce62-4661-9cdc-74f81f3fed47

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace GSplitBad

noncomputable def inst (s : ℕ) (hs : 2 ≤ s) : Instance (s + 1) (Fin 2) where
  budget := 2
  approvals := fun i => if i.val < s then {0} else {1}
  cost := fun p => if p = 0 then 2 else 1
  n_pos := Nat.succ_pos s
  budget_pos := by norm_num
  cost_pos := fun p => by split_ifs <;> norm_num
  support_nonempty := fun p => by
    fin_cases p
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [if_pos (show (0:ℕ) < s by omega)]; simp
    · exact ⟨Fin.last s, by simp⟩

variable (s : ℕ) (hs : 2 ≤ s)

lemma cost0 : (inst s hs).cost 0 = 2 := by simp [inst]
lemma cost1 : (inst s hs).cost 1 = 1 := by simp [inst]
lemma cset_empty : costSet (inst s hs) ∅ = 0 := by simp [costSet]
lemma cset1 : costSet (inst s hs) {1} = 1 := by simp [costSet, cost1]
lemma cset0 : costSet (inst s hs) {0} = 2 := by simp [costSet, cost0]

lemma fin2 (q : Fin 2) : q = 0 ∨ q = 1 := by fin_cases q <;> simp

lemma appr (i : Fin (s + 1)) : (inst s hs).approvals i = if i.val < s then {0} else {1} := rfl

lemma mem_supp (i : Fin (s + 1)) (p : Fin 2) :
    i ∈ supporters (inst s hs) p ↔ p ∈ (inst s hs).approvals i := by
  simp [supporters]

lemma supp_lt : (supporters (inst s hs) 1).card < (supporters (inst s hs) 0).card := by
  have h1 : supporters (inst s hs) 1 ⊆ {Fin.last s} := by
    intro i hi
    rw [mem_supp, appr] at hi
    simp only [Finset.mem_singleton]
    split_ifs at hi with h
    · simp at hi
    · ext; simp; have := i.isLt; omega
  have h0 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (s + 1))) ⊆ supporters (inst s hs) 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_supp, appr]
    rcases hi with rfl | rfl
    · rw [if_pos (by simp; omega)]; simp
    · rw [if_pos (by simp; omega)]; simp
  have c1 := Finset.card_le_card h1
  have c0 := Finset.card_le_card h0
  rw [Finset.card_singleton] at c1
  rw [Finset.card_pair (by simp [Fin.ext_iff])] at c0
  omega

lemma welfare1 : welfare (inst s hs) {1} = 1 := by
  simp only [welfare, costSatisfaction]
  rw [Fin.sum_univ_castSucc]
  have hc : ∀ i : Fin s, costSet (inst s hs) ({1} ∩ (inst s hs).approvals (Fin.castSucc i)) = 0 := by
    intro i
    have : (Fin.castSucc i).val < s := i.isLt
    simp [inst, this, costSet]
  have hl : costSet (inst s hs) ({1} ∩ (inst s hs).approvals (Fin.last s)) = 1 := by
    simp [inst, costSet]
  simp [hc, hl]

lemma welfare0 : welfare (inst s hs) {0} = 2 * s := by
  simp only [welfare, costSatisfaction]
  rw [Fin.sum_univ_castSucc]
  have hc : ∀ i : Fin s, costSet (inst s hs) ({0} ∩ (inst s hs).approvals (Fin.castSucc i)) = 2 := by
    intro i
    have : (Fin.castSucc i).val < s := i.isLt
    simp [inst, this, costSet]
  have hl : costSet (inst s hs) ({0} ∩ (inst s hs).approvals (Fin.last s)) = 0 := by
    simp [inst, costSet]
  simp [hc, hl]; ring

lemma greedy2 (Q : Finset (Fin 2)) (hQ : GreedyRun (inst s hs) 2 .standard ∅ Q) : Q = {0} := by
  have key : ∀ S Q, GreedyRun (inst s hs) 2 .standard S Q → S = ∅ → Q = {0} := by
    intro S Q h
    induction h with
    | stop S hstop =>
        intro hS; subst hS
        have := hstop 0 (by simp); rw [cset_empty, cost0] at this; norm_num at this
    | stop_early S p hv _ _ => cases hv
    | step_standard S T p _ hmax hrest _ =>
        intro hS; subst hS
        have hp0 : p = 0 := by
          rcases fin2 p with rfl | rfl
          · rfl
          · have := hmax.2 0 ⟨by simp, by rw [cset_empty, cost0]; norm_num⟩
            have := supp_lt s hs; omega
        subst hp0
        simp only [insert_empty_eq] at hrest
        cases hrest with
        | stop _ _ => rfl
        | stop_early _ _ hv _ _ => cases hv
        | step_standard _ _ q _ hmax' _ =>
            exfalso
            obtain ⟨hq, hc⟩ := hmax'.1
            rcases fin2 q with rfl | rfl
            · simp at hq
            · rw [cset0, cost1] at hc; norm_num at hc
        | step_early _ _ _ hv _ _ _ => cases hv
    | step_early S T p hv _ _ _ _ => cases hv
  exact key ∅ Q hQ rfl

end GSplitBad

open GSplitBad in
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (I : Instance n (Fin 2)) (T Pstar : Finset (Fin 2)),
      IsGreedyOutcome I .standard (I.budget / 2) ∅ T ∧
      IsGreedyOutcome I .standard I.budget T Pstar ∧
      ∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q → welfare I Pstar < ε * welfare I Q := by
  obtain ⟨s, hs⟩ := exists_nat_gt (1 / ε + 2)
  have hs2 : 2 ≤ s := by
    have : (2 : ℝ) < s := by have := one_div_pos.mpr hε; linarith
    exact_mod_cast this.le
  have hb : (inst s hs2).budget = 2 := rfl
  have hS1 : MaxSupportAffordable (inst s hs2) 1 ∅ 1 := by
    refine ⟨⟨by simp, by rw [cset_empty, cost1]; norm_num⟩, fun q hq => ?_⟩
    rcases fin2 q with rfl | rfl
    · have := hq.2; rw [cset_empty, cost0] at this; norm_num at this
    · exact le_rfl
  have hex1 : ExhaustiveAt (inst s hs2) 1 {1} := by
    intro q hq
    rcases fin2 q with rfl | rfl
    · rw [cset1, cost0]; norm_num
    · simp at hq
  have hex2 : ExhaustiveAt (inst s hs2) 2 {1} := by
    intro q hq
    rcases fin2 q with rfl | rfl
    · rw [cset1, cost0]; norm_num
    · simp at hq
  refine ⟨s + 1, inst s hs2, {1}, {1}, ?_, ?_, ?_⟩
  · rw [hb]; norm_num
    exact GreedyRun.step_standard ∅ {1} 1 rfl hS1 (by simpa using GreedyRun.stop _ hex1)
  · rw [hb]; exact GreedyRun.stop _ hex2
  · intro Q hQ
    rw [hb] at hQ
    rw [greedy2 s hs2 Q hQ, welfare0, welfare1]
    have h1 : 1 / ε < s := by linarith
    rw [div_lt_iff₀ hε] at h1
    nlinarith

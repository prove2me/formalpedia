-- Prove2me | solution 1 for MixedPB.greedy_cc_unit_cost_budget_ge_voters_represents_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:58:08.880163+00:00
-- url     : https://prove2.me/submissions/b94fe109-36e6-400c-9731-374c14e025d5

import Theorems.hex_67.hex_00.Thm_MixedPB_greedy_cc_score_eq_represented_gain
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC

set_option autoImplicit false

namespace MixedPB
namespace GCCFullCover

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Number of represented voters. -/
def rep (I : Instance n P) (S : Finset P) : ℕ :=
  (Finset.univ.filter fun i => (I.approvals i ∩ S).Nonempty).card

lemma rep_le (I : Instance n P) (S : Finset P) : rep I S ≤ n := by
  unfold rep
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

lemma rep_lt (I : Instance n P) (S : Finset P) (i : Fin n) (hi : I.approvals i ∩ S = ∅) :
    rep I S < n := by
  unfold rep
  have hsub : (Finset.univ.filter fun i => (I.approvals i ∩ S).Nonempty) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have : i ∈ Finset.univ.filter fun i => (I.approvals i ∩ S).Nonempty := by rw [h]; simp
    simp [hi] at this
  calc _ < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hsub
    _ = n := by simp

lemma inv (I : Instance n P) (hu : ∀ p, I.cost p = 1) (happ : ∀ i, (I.approvals i).Nonempty)
    (B : ℝ) (hB : (n : ℝ) ≤ B) {S T : Finset P} (h : GreedyCCRun I B S T) :
    S.card ≤ rep I S → ∀ i, (I.approvals i ∩ T).Nonempty := by
  have hcs : ∀ S : Finset P, costSet I S = S.card := fun S => by simp [costSet, hu]
  -- an unrepresented voter's project is affordable
  have key : ∀ S : Finset P, S.card ≤ rep I S → ∀ i, I.approvals i ∩ S = ∅ →
      ∃ q ∈ I.approvals i, AffordableAt I B S q := by
    intro S hS i hi
    obtain ⟨q, hq⟩ := happ i
    refine ⟨q, hq, fun hqS => ?_, ?_⟩
    · have : q ∈ I.approvals i ∩ S := Finset.mem_inter.mpr ⟨hq, hqS⟩
      rw [hi] at this; simp at this
    · rw [hcs, hu]
      have := rep_lt I S i hi
      have h2 : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast (show S.card + 1 ≤ n by omega)
      linarith
  induction h with
  | stop S hstop =>
    intro hS
    rcases hstop with hex | hall
    · intro i
      by_contra hne
      have hi : I.approvals i ∩ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨q, _, hqaff⟩ := key S hS i hi
      exact absurd hqaff.2 (not_le.mpr (hex q hqaff.1))
    · exact hall
  | step S T p hunrep haff hmax _ ih =>
    intro hS
    apply ih
    obtain ⟨i, hi⟩ := hunrep
    obtain ⟨q, hqi, hqaff⟩ := key S hS i hi
    have hsq := hmax q hqaff
    unfold greedyCCScore at hsq
    rw [hu, hu, div_one, div_one] at hsq
    have hq1 : 1 ≤ ((supporters I q).filter fun j => I.approvals j ∩ S = ∅).card := by
      apply Finset.card_pos.mpr
      refine ⟨i, ?_⟩
      simp [supporters, hqi, hi]
    have hp1 : 1 ≤ ((supporters I p).filter fun j => I.approvals j ∩ S = ∅).card := by
      exact_mod_cast (show (1 : ℝ) ≤ _ from le_trans (by exact_mod_cast hq1) hsq)
    have hgain := greedy_cc_score_eq_represented_gain I S p
    have hcard := Finset.card_insert_le p S
    unfold rep at hS ⊢
    omega

end GCCFullCover
end MixedPB

open MixedPB MixedPB.GCCFullCover in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hu : ∀ p, I.cost p = 1) (happ : ∀ i, (I.approvals i).Nonempty)
    (B : ℝ) (hB : (n : ℝ) ≤ B) (T : Finset P) (hT : GreedyCCRun I B ∅ T) :
    ∀ i, (I.approvals i ∩ T).Nonempty :=
  inv I hu happ B hB hT (by simp)

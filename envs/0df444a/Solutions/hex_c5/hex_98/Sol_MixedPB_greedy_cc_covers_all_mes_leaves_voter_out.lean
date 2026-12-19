-- Prove2me | solution 1 for MixedPB.greedy_cc_covers_all_mes_leaves_voter_out
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:52:35.062427+00:00
-- url     : https://prove2.me/submissions/2d6df2e0-d65d-4ebb-b245-226143c0ac29

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB
namespace MESvsGCC

/-- Voters 0, 1 approve projects 0 and 1 (cost 1 each); voter 2 approves project 2
(cost 11/10); budget 21/10. -/
noncomputable def inst : Instance 3 (Fin 3) where
  budget := 21 / 10
  approvals := ![{0, 1}, {0, 1}, {2}]
  cost := ![1, 1, 11 / 10]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma bud : inst.budget = 21 / 10 := rfl
lemma appr : inst.approvals = ![{0, 1}, {0, 1}, {2}] := rfl
lemma c0 : inst.cost 0 = 1 := rfl
lemma c1 : inst.cost 1 = 1 := rfl
lemma c2 : inst.cost 2 = 11 / 10 := rfl

lemma sup0 : supporters inst 0 = {0, 1} := by simp only [supporters, appr]; decide
lemma sup1 : supporters inst 1 = {0, 1} := by simp only [supporters, appr]; decide
lemma sup2 : supporters inst 2 = {2} := by simp only [supporters, appr]; decide

lemma cs (S : Finset (Fin 3)) : costSet inst S =
    (if (0 : Fin 3) ∈ S then 1 else 0) + (if (1 : Fin 3) ∈ S then 1 else 0) +
      (if (2 : Fin 3) ∈ S then 11 / 10 else 0) := by
  unfold costSet
  have h : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_lhs => rw [h]
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [c0, c1, c2]

lemma aff_iff (S : Finset (Fin 3)) (q : Fin 3) :
    AffordableAt inst inst.budget S q ↔ q ∉ S ∧ costSet inst S + inst.cost q ≤ 21 / 10 :=
  Iff.rfl

def Good (S : Finset (Fin 3)) : Prop :=
  S = ∅ ∨ S = {0} ∨ S = {1} ∨ ∀ i, (inst.approvals i ∩ S).Nonempty

lemma score_def (S : Finset (Fin 3)) (q : Fin 3) :
    greedyCCScore inst S q =
      ((supporters inst q).filter fun i => inst.approvals i ∩ S = ∅).card / inst.cost q := rfl

lemma cc_inv {S T : Finset (Fin 3)} (h : GreedyCCRun inst inst.budget S T) :
    Good S → ∀ i, (inst.approvals i ∩ T).Nonempty := by
  induction h with
  | stop S hstop =>
    intro hg
    rcases hstop with hex | hall
    · rcases hg with rfl | rfl | rfl | hall
      · have := hex 2 (by simp); rw [cs, c2, bud] at this; simp at this; norm_num at this
      · have := hex 2 (by simp); rw [cs, c2, bud] at this; simp at this; norm_num at this
      · have := hex 2 (by simp); rw [cs, c2, bud] at this; simp at this; norm_num at this
      · exact hall
    · exact hall
  | step S T p hunrep haff hmax _ ih =>
    intro hg
    apply ih
    obtain ⟨u, hu⟩ := hunrep
    rcases hg with rfl | rfl | rfl | hall
    · have h2 := hmax 0 ⟨by simp, by rw [cs, c0, bud]; norm_num⟩
      rw [score_def, score_def] at h2
      fin_cases p
      · right; left; rfl
      · right; right; left; rfl
      · exfalso
        have e0 : ((supporters inst 0).filter fun i => inst.approvals i ∩ ∅ = ∅).card = 2 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ ∅ = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h2
        rw [e0, e2, c0, c2] at h2; norm_num at h2
    · have h2 := hmax 2 ⟨by decide, by rw [cs, c2, bud]; simp; norm_num⟩
      rw [score_def, score_def] at h2
      fin_cases p
      · exact absurd haff.1 (by simp)
      · exfalso
        have e1 : ((supporters inst 1).filter fun i => inst.approvals i ∩ {0} = ∅).card = 0 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ {0} = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h2
        rw [e1, e2, c1, c2] at h2; norm_num at h2
      · right; right; right
        intro i; fin_cases i <;> simp only [appr] <;> decide
    · have h2 := hmax 2 ⟨by decide, by rw [cs, c2, bud]; simp; norm_num⟩
      rw [score_def, score_def] at h2
      fin_cases p
      · exfalso
        have e1 : ((supporters inst 0).filter fun i => inst.approvals i ∩ {1} = ∅).card = 0 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ {1} = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h2
        rw [e1, e2, c0, c2] at h2; norm_num at h2
      · exact absurd haff.1 (by simp)
      · right; right; right
        intro i; fin_cases i <;> simp only [appr] <;> decide
    · exact absurd (hall u) (by simp [hu])

lemma supp01' (q : Fin 3) (hq : q ≠ 2) : supporters inst q = {0, 1} := by
  fin_cases q
  · exact sup0
  · exact sup1
  · exact absurd rfl hq

lemma cost01' (q : Fin 3) (hq : q ≠ 2) : inst.cost q = 1 := by
  fin_cases q
  · rfl
  · rfl
  · exact absurd rfl hq

lemma sum3 (g : Fin 3 → ℝ) : ∑ i ∈ ({0, 1} : Finset (Fin 3)), g i = g 0 + g 1 := by
  rw [Finset.sum_pair (by decide)]

noncomputable def s0 : MESState 3 (Fin 3) := ⟨∅, fun _ => 7 / 10⟩

lemma funds01 (s : MESState 3 (Fin 3)) (q : Fin 3) (hq : q ≠ 2) :
    SupporterFunds inst s q = s.remaining 0 + s.remaining 1 := by
  unfold SupporterFunds; rw [supp01' q hq, sum3]

lemma rate_half (q : Fin 3) (hq : q ≠ 2) (σ : ℝ) (h : MESRate inst inst.cost s0 q σ) :
    σ = 1 / 2 := by
  obtain ⟨hσ, he⟩ := h
  rw [supp01' q hq, sum3, cost01' q hq] at he
  simp only [s0, mul_one] at he
  rcases le_total σ (7 / 10) with h1 | h1
  · rw [min_eq_right h1] at he; linarith
  · rw [min_eq_left h1] at he; norm_num at he

lemma not_purch2 : ¬ MESPurchasable inst s0 2 := by
  rintro ⟨-, h⟩
  unfold SupporterFunds at h
  rw [sup2, c2] at h
  simp [s0] at h; norm_num at h

lemma selects0 : MESSelects inst inst.cost s0 0 (1 / 2) := by
  refine ⟨⟨by simp [s0], ?_⟩, ⟨⟨by norm_num, ?_⟩, ?_⟩, ?_⟩
  · rw [funds01 s0 0 (by decide), c0]; simp [s0]; norm_num
  · rw [supp01' 0 (by decide), sum3, c0]; simp [s0]; norm_num
  · intro q hq; rw [rate_half 0 (by decide) q hq]
  · intro q σ hq hσ
    by_cases h2 : q = 2
    · subst h2; exact absurd hq not_purch2
    · rw [rate_half q h2 σ hσ.1]

lemma terminal : MESTerminal inst (mesNext inst inst.cost s0 0 (1 / 2)) := by
  intro p hp
  have hp0 : p ≠ 0 := by rintro rfl; simp [mesNext] at hp
  have hp12 : p = 1 ∨ p = 2 := by fin_cases p <;> simp_all
  rcases hp12 with rfl | rfl
  · rw [funds01 _ 1 (by decide), c1]
    simp [mesNext, s0, sup0, c0]; norm_num
  · unfold SupporterFunds; rw [sup2, c2]
    simp [mesNext, s0, sup0, c0]; norm_num

end MESvsGCC
end MixedPB

open MixedPB MixedPB.MESvsGCC in
theorem solution :
    ∃ I : Instance 3 (Fin 3),
      (∀ T, GreedyCCRun I I.budget ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) ∧
      ∃ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / 3) Q ∧ ∃ i, I.approvals i ∩ Q = ∅ := by
  refine ⟨inst, fun T h => cc_inv h (Or.inl rfl), {0}, ?_, 2, ?_⟩
  · have hb : (fun _ : Fin 3 => inst.budget / 3) = fun _ => 7 / 10 := by
      funext _; rw [bud]; norm_num
    rw [hb]
    refine ⟨mesNext inst inst.cost s0 0 (1 / 2), ?_, terminal, by simp [mesNext, s0]⟩
    exact MESRun.step s0 _ _ 0 (1 / 2) selects0 rfl (MESRun.refl _)
  · rw [appr]; decide

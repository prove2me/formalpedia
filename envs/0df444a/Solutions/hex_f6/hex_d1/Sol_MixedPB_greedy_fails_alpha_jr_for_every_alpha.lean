-- Prove2me | solution 1 for MixedPB.greedy_fails_alpha_jr_for_every_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:07:48.976005+00:00
-- url     : https://prove2.me/submissions/6c154f98-9a36-42dc-9044-716cadce6428

import Theorems.hex_d7.hex_f3.Thm_MixedPB_exists_greedy_outcome
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace GMin

variable (g : ℕ)

/-- Voters `i < g` form the minority and approve only the last project `q`;
the other `g + 1` voters approve the `2g+1` majority projects. -/
noncomputable def inst (hg : 1 ≤ g) : Instance (2 * g + 1) (Fin (2 * g + 2)) where
  budget := 2 * g + 1
  approvals := fun i => Finset.univ.filter fun j =>
    (i.val < g ∧ j = Fin.last (2 * g + 1)) ∨ (g ≤ i.val ∧ j.val < 2 * g + 1)
  cost := fun _ => 1
  n_pos := by omega
  budget_pos := by positivity
  cost_pos := fun _ => by norm_num
  support_nonempty := fun j => by
    by_cases h : j.val < 2 * g + 1
    · exact ⟨⟨g, by omega⟩, by simp; omega⟩
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have : j = Fin.last (2 * g + 1) := by ext; simp; omega
      simp [this]; omega

variable {g} (hg : 1 ≤ g)

lemma mem_supp (j : Fin (2 * g + 2)) (i : Fin (2 * g + 1)) :
    i ∈ supporters (inst g hg) j ↔
      ((i.val < g ∧ j = Fin.last (2 * g + 1)) ∨ (g ≤ i.val ∧ j.val < 2 * g + 1)) := by
  simp [supporters, inst]

lemma card_filter_lt (N a : ℕ) (h : a ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.val < a)).card = a := by
  have : (Finset.univ.filter (fun j : Fin N => j.val < a)).map Fin.valEmbedding =
      Finset.range a := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨b, h1, rfl⟩; exact h1
    · intro h1; exact ⟨⟨x, by omega⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Finset.card_range]

lemma supp_q : supporters (inst g hg) (Fin.last (2 * g + 1)) =
    Finset.univ.filter (fun i : Fin (2 * g + 1) => i.val < g) := by
  ext i; rw [mem_supp]; simp

lemma card_q : (supporters (inst g hg) (Fin.last (2 * g + 1))).card = g := by
  rw [supp_q, card_filter_lt _ _ (by omega)]

lemma card_a (a : Fin (2 * g + 2)) (ha : a.val < 2 * g + 1) :
    (supporters (inst g hg) a).card = g + 1 := by
  have : supporters (inst g hg) a =
      (Finset.univ.filter (fun i : Fin (2 * g + 1) => i.val < g))ᶜ := by
    ext i; rw [mem_supp]; simp [ha, Fin.ext_iff]; omega
  rw [this, Finset.card_compl, card_filter_lt _ _ (by omega)]; simp; omega

lemma costSet_eq (S : Finset (Fin (2 * g + 2))) : costSet (inst g hg) S = S.card := by
  simp [costSet, inst]

lemma q_never (S T : Finset (Fin (2 * g + 2)))
    (h : GreedyRun (inst g hg) (2 * g + 1) .standard S T) :
    Fin.last (2 * g + 1) ∉ S → Fin.last (2 * g + 1) ∉ T := by
  induction h with
  | stop _ _ => exact id
  | stop_early _ _ hv _ _ => cases hv
  | step_early _ _ _ hv _ _ _ _ => cases hv
  | step_standard S T p _ hmax _ ih =>
      intro hqS
      apply ih
      have hp : p ≠ Fin.last (2 * g + 1) := by
        rintro rfl
        have hc := hmax.1.2
        rw [costSet_eq] at hc
        have hcost : (inst g hg).cost (Fin.last (2 * g + 1)) = 1 := rfl
        rw [hcost] at hc
        have hScard : S.card ≤ 2 * g := by
          have : (S.card : ℝ) ≤ 2 * g := by linarith
          exact_mod_cast this
        -- some majority project is unselected
        have hex : ∃ a, a ∉ S ∧ a ≠ Fin.last (2 * g + 1) := by
          by_contra hne
          simp only [not_exists, not_and, not_not] at hne
          have hsub : Finset.univ.erase (Fin.last (2 * g + 1)) ⊆ S := by
            intro a ha
            by_contra haS; exact (Finset.mem_erase.mp ha).1 (hne a haS)
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin] at this
          omega
        obtain ⟨a, haS, haq⟩ := hex
        have ha : a.val < 2 * g + 1 := by
          have := a.isLt
          by_contra hc'
          exact haq (by ext; simp; omega)
        have haff : AffordableAt (inst g hg) (2 * g + 1) S a := by
          refine ⟨haS, ?_⟩
          rw [costSet_eq]
          have hcost' : (inst g hg).cost a = 1 := rfl
          rw [hcost']; linarith
        have := hmax.2 a haff
        rw [card_a hg a ha, card_q hg] at this
        omega
      simp [hqS, Ne.symm hp]

end GMin

open GMin in
theorem solution (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyOutcome I .standard I.budget ∅ Q) ∧
      ∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ (∀ i ∈ N', I.approvals i ∩ Q = ∅) ∧
          ∃ p ∈ commonApproved I N' \ Q, I.cost p ≤ α * (N'.card : ℝ) * I.budget / (n : ℝ) := by
  set g := ⌈1 / α⌉₊ with hgdef
  have hg : 1 ≤ g := by
    rw [hgdef]; exact Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hαg : 1 ≤ α * g := by
    have := Nat.le_ceil (1 / α)
    rw [← hgdef] at this
    rw [div_le_iff₀ hα] at this; linarith
  refine ⟨2 * g + 1, 2 * g + 2, inst g hg, exists_greedy_outcome _ _ _, ?_⟩
  intro Q hQ
  have hqQ : Fin.last (2 * g + 1) ∉ Q := by
    have hb : (inst g hg).budget = 2 * g + 1 := rfl
    rw [hb] at hQ
    exact q_never hg ∅ Q hQ (by simp)
  have hNe : (Finset.univ.filter (fun i : Fin (2 * g + 1) => i.val < g)).Nonempty :=
    ⟨⟨0, by omega⟩, by simp; omega⟩
  have hcommon : Fin.last (2 * g + 1) ∈
      commonApproved (inst g hg) (Finset.univ.filter (fun i : Fin (2 * g + 1) => i.val < g)) \ Q := by
    refine Finset.mem_sdiff.mpr ⟨?_, hqQ⟩
    simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    simp [inst]; omega
  refine ⟨_, hNe, ?_, _, hcommon, ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    ext j
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hj hjQ
    simp only [inst, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact hqQ hjQ
    · omega
  · have hcard : (Finset.univ.filter (fun i : Fin (2 * g + 1) => i.val < g)).card = g :=
      card_filter_lt _ _ (by omega)
    rw [hcard]
    have hb : (inst g hg).budget = 2 * g + 1 := rfl
    have hc : (inst g hg).cost (Fin.last (2 * g + 1)) = 1 := rfl
    rw [hb, hc]
    have hn : ((2 * g + 1 : ℕ) : ℝ) = 2 * g + 1 := by push_cast; ring
    rw [hn]
    have hpos : (0 : ℝ) < 2 * g + 1 := by positivity
    rw [mul_div_assoc, div_self hpos.ne', mul_one]
    linarith

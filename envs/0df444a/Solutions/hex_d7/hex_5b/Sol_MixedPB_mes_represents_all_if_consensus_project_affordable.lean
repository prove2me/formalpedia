-- Prove2me | solution 1 for MixedPB.mes_represents_all_if_consensus_project_affordable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:39:10.39061+00:00
-- url     : https://prove2.me/submissions/9dccfe4e-2bf8-4783-b909-8e110fea4bb0

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB
namespace MESConsensus

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma card_pos (I : Instance n P) (q : P) : (0 : ℝ) < (supporters I q).card := by
  exact_mod_cast Finset.card_pos.mpr (I.support_nonempty q)

lemma rate_ge (I : Instance n P) (β : ℝ) (q : P) (σ : ℝ)
    (h : MESRate I I.cost ⟨∅, fun _ => β⟩ q σ) : 1 / ((supporters I q).card : ℝ) ≤ σ := by
  obtain ⟨_, hs⟩ := h
  have hs' : ((supporters I q).card : ℝ) * min β (σ * I.cost q) = I.cost q := by
    have e : ∑ i ∈ supporters I q, min ((fun _ : Fin n => β) i) (σ * I.cost q) =
        (supporters I q).card * min β (σ * I.cost q) := by simp [Finset.sum_const]
    rw [← e]; exact hs
  have hN := card_pos I q
  have hc := I.cost_pos q
  have hle : I.cost q ≤ (supporters I q).card * (σ * I.cost q) := by
    calc I.cost q = (supporters I q).card * min β (σ * I.cost q) := hs'.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_right _ _) hN.le
  rw [div_le_iff₀ hN]
  nlinarith

lemma chosen_mono (I : Instance n P) {s u : MESState n P} (h : MESRun I I.cost s u) :
    s.chosen ⊆ u.chosen := by
  induction h with
  | refl => exact le_rfl
  | step s t u p ρ _ ht _ ih =>
    subst ht
    exact (Finset.subset_insert p s.chosen).trans ih

end MESConsensus
end MixedPB

open MixedPB MixedPB.MESConsensus in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (y : P) (hy : supporters I y = Finset.univ) (hcost : I.cost y ≤ I.budget)
    (Q : Finset P) (hQ : IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q) :
    ∀ i, (I.approvals i ∩ Q).Nonempty := by
  obtain ⟨s, hrun, hterm, hQs⟩ := hQ
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hcardy : ((supporters I y).card : ℝ) = n := by rw [hy]; simp
  have hcy := I.cost_pos y
  -- `y` is purchasable at rate `1/n`
  have hpurch : MESPurchasable I ⟨∅, fun _ => I.budget / n⟩ y := by
    refine ⟨by simp, ?_⟩
    simp only [SupporterFunds, Finset.sum_const, nsmul_eq_mul]
    rw [hcardy]; field_simp; exact hcost
  have hleast : IsLeastMESRate I I.cost ⟨∅, fun _ => I.budget / n⟩ y (1 / n) := by
    refine ⟨⟨by positivity, ?_⟩, fun σ hσ => ?_⟩
    · simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hcardy]
      have : 1 / (n : ℝ) * I.cost y ≤ I.budget / n := by
        rw [div_mul_eq_mul_div, one_mul]; exact div_le_div_of_nonneg_right hcost hn.le
      rw [min_eq_right this]; field_simp
    · have := rate_ge I _ y σ hσ; rwa [hcardy] at this
  cases hrun with
  | refl =>
    exfalso
    have := hterm y (by simp)
    linarith [hpurch.2]
  | step _ t _ p ρ hsel ht hrest =>
    have hρp := rate_ge I _ p ρ hsel.2.1.1
    have hρy := hsel.2.2 y (1 / n) hpurch hleast
    have hNp := card_pos I p
    have hcardp : (n : ℝ) ≤ (supporters I p).card := by
      have h1 : 1 / ((supporters I p).card : ℝ) ≤ 1 / n := le_trans hρp hρy
      rwa [one_div_le_one_div hNp hn] at h1
    have hfull : supporters I p = Finset.univ := by
      apply Finset.eq_univ_of_card
      have : (supporters I p).card ≤ n := by
        have := Finset.card_le_univ (supporters I p); rwa [Fintype.card_fin] at this
      have h2 : n ≤ (supporters I p).card := by exact_mod_cast hcardp
      rw [Fintype.card_fin]; omega
    have hpQ : p ∈ Q := by
      rw [← hQs]
      apply chosen_mono I hrest
      subst ht; simp [mesNext]
    intro i
    have hi : i ∈ supporters I p := by rw [hfull]; simp
    simp only [supporters, Finset.mem_filter] at hi
    exact ⟨p, Finset.mem_inter.mpr ⟨hi.2, hpQ⟩⟩

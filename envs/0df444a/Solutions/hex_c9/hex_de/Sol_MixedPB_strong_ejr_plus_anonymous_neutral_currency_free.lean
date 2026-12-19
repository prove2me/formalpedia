-- Prove2me | solution 1 for MixedPB.strong_ejr_plus_anonymous_neutral_currency_free
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:33:23.416296+00:00
-- url     : https://prove2.me/submissions/15e3b8c0-d8ec-4d21-9ae5-202b24e3571f

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

open MixedPB

namespace StrongSym

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

section anon
variable (I I' : Instance n P) (τ : Fin n ≃ Fin n)
  (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
  (G : GeneralSatisfaction I) (G' : GeneralSatisfaction I') (hμ : G'.μ = G.μ)
include happ

lemma mem_supp (p : P) (i : Fin n) : i ∈ supporters I' p ↔ τ i ∈ supporters I p := by
  unfold supporters; simp [happ]

lemma inter_card (N' : Finset (Fin n)) (q : P) :
    (N' ∩ supporters I' q).card = (N'.map τ.toEmbedding ∩ supporters I q).card := by
  have : (N' ∩ supporters I' q).map τ.toEmbedding = N'.map τ.toEmbedding ∩ supporters I q := by
    ext j
    obtain ⟨i, rfl⟩ := τ.surjective j
    simp [mem_supp I I' τ happ]
  rw [← this, Finset.card_map]

include hcost hμ

lemma term_anon (N' : Finset (Fin n)) (p q : P) :
    strongEJRTerm I' G' N' p q = strongEJRTerm I G (N'.map τ.toEmbedding) p q := by
  unfold strongEJRTerm
  rw [hμ, hcost, inter_card I I' τ happ, inter_card I I' τ happ]

lemma strong_anon (hbud : I'.budget = I.budget) (α : ℝ) (T : Finset P)
    (h : StrongEJRPlus I G α T) : StrongEJRPlus I' G' α T := by
  intro p hp N' hN'
  have hN : (N'.map τ.toEmbedding ∩ supporters I p).Nonempty := by
    obtain ⟨i, hi⟩ := hN'
    rw [Finset.mem_inter] at hi
    exact ⟨τ i, Finset.mem_inter.2 ⟨Finset.mem_map_of_mem _ hi.1,
      (mem_supp I I' τ happ p i).1 hi.2⟩⟩
  obtain ⟨j, hj, hlt⟩ := h p hp _ hN
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
  refine ⟨i, hi, ?_⟩
  rw [hbud, happ]
  simp only [term_anon I I' τ happ hcost G G' hμ]
  exact hlt

end anon

section neutral
variable (I I' : Instance n P) (σ : P ≃ P)
  (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
  (hcost : ∀ p, I'.cost (σ p) = I.cost p)
  (G : GeneralSatisfaction I) (G' : GeneralSatisfaction I') (hμ : ∀ p, G'.μ (σ p) = G.μ p)
include happ

lemma nsupp (p : P) : supporters I' (σ p) = supporters I p := by
  unfold supporters; simp [happ]

include hcost hμ

lemma term_neutral (N' : Finset (Fin n)) (p q : P) :
    strongEJRTerm I' G' N' (σ p) (σ q) = strongEJRTerm I G N' p q := by
  unfold strongEJRTerm
  rw [hμ, hμ, hcost, hcost, nsupp I I' σ happ, nsupp I I' σ happ]

lemma strong_neutral (hbud : I'.budget = I.budget) (α : ℝ) (T : Finset P)
    (h : StrongEJRPlus I G α T) : StrongEJRPlus I' G' α (T.map σ.toEmbedding) := by
  intro p' hp' N' hN'
  obtain ⟨p, rfl⟩ := σ.surjective p'
  have hp : p ∉ T := by simpa using hp'
  rw [nsupp I I' σ happ] at hN'
  obtain ⟨i, hi, hlt⟩ := h p hp N' hN'
  refine ⟨i, hi, ?_⟩
  have e : insert (σ p) (T.map σ.toEmbedding) ∩ I'.approvals i =
      ((insert p T) ∩ I.approvals i).map σ.toEmbedding := by
    rw [happ, Finset.map_inter, Finset.map_insert]; rfl
  rw [hbud, e, Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, term_neutral I I' σ happ hcost G G' hμ]
  exact hlt

end neutral

section currency
variable (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
  (hcost : ∀ p, I'.cost p = s * I.cost p)
  (G : GeneralSatisfaction I) (G' : GeneralSatisfaction I') (hμ : G'.μ = G.μ)
include happ

lemma csupp (p : P) : supporters I' p = supporters I p := by
  unfold supporters; rw [happ]

include hs hcost hμ

lemma term_currency (N' : Finset (Fin n)) (p q : P) :
    strongEJRTerm I' G' N' p q = s * strongEJRTerm I G N' p q := by
  unfold strongEJRTerm
  rw [hμ, hcost, hcost, csupp I I' happ, csupp I I' happ, mul_div_assoc, mul_div_assoc,
    ← mul_min_of_nonneg _ _ hs.le]
  ring

lemma strong_currency (hbud : I'.budget = s * I.budget) (α : ℝ) (T : Finset P) :
    StrongEJRPlus I' G' α T ↔ StrongEJRPlus I G α T := by
  unfold StrongEJRPlus
  have key : ∀ (p : P) (N' : Finset (Fin n)) (i : Fin n),
      α * I'.budget / (n : ℝ) <
          ∑ q ∈ insert p T ∩ I'.approvals i, strongEJRTerm I' G' N' p q ↔
        α * I.budget / (n : ℝ) < ∑ q ∈ insert p T ∩ I.approvals i, strongEJRTerm I G N' p q := by
    intro p N' i
    rw [happ, hbud]
    simp only [term_currency I I' s hs happ hcost G G' hμ]
    rw [← Finset.mul_sum, show α * (s * I.budget) / (n : ℝ) = s * (α * I.budget / (n : ℝ)) by ring,
      mul_lt_mul_iff_of_pos_left hs]
  simp only [key]
  simp only [csupp I I' happ]

end currency

end StrongSym

open StrongSym in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (α : ℝ) :
    (∀ (I I' : Instance n P) (τ : Fin n ≃ Fin n) (G : GeneralSatisfaction I)
      (G' : GeneralSatisfaction I') (T : Finset P),
      (∀ i, I'.approvals i = I.approvals (τ i)) → I'.cost = I.cost → G'.μ = G.μ →
      I'.budget = I.budget → StrongEJRPlus I G α T → StrongEJRPlus I' G' α T) ∧
    (∀ (I I' : Instance n P) (σ : P ≃ P) (G : GeneralSatisfaction I)
      (G' : GeneralSatisfaction I') (T : Finset P),
      (∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding) →
      (∀ p, I'.cost (σ p) = I.cost p) → (∀ p, G'.μ (σ p) = G.μ p) →
      I'.budget = I.budget →
      StrongEJRPlus I G α T → StrongEJRPlus I' G' α (T.map σ.toEmbedding)) ∧
    (∀ (I I' : Instance n P) (s : ℝ) (G : GeneralSatisfaction I)
      (G' : GeneralSatisfaction I') (T : Finset P), 0 < s →
      I'.approvals = I.approvals → (∀ p, I'.cost p = s * I.cost p) → G'.μ = G.μ →
      I'.budget = s * I.budget → (StrongEJRPlus I' G' α T ↔ StrongEJRPlus I G α T)) :=
  ⟨fun I I' τ G G' T happ hcost hμ hbud =>
      strong_anon I I' τ happ hcost G G' hμ hbud α T,
    fun I I' σ G G' T happ hcost hμ hbud =>
      strong_neutral I I' σ happ hcost G G' hμ hbud α T,
    fun I I' s G G' T hs happ hcost hμ hbud =>
      strong_currency I I' s hs happ hcost G G' hμ hbud α T⟩

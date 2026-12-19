-- Prove2me | solution 1 for MixedPB.seq_phragmen_bos_ejr_plus_neutral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:12:35.680139+00:00
-- url     : https://prove2.me/submissions/3482a8d4-49d7-446b-8851-fd7809f54f79

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

open MixedPB

namespace Neutral2

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma mem_map (σ : P ≃ P) (S : Finset P) (p : P) : σ p ∈ S.map σ.toEmbedding ↔ p ∈ S := by
  simp

lemma map_insert (σ : P ≃ P) (S : Finset P) (p : P) :
    (insert p S).map σ.toEmbedding = insert (σ p) (S.map σ.toEmbedding) := by
  simp [Finset.map_insert]

section
variable (I I' : Instance n P) (σ : P ≃ P)
  (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
  (hcost : ∀ p, I'.cost (σ p) = I.cost p)
include happ hcost

lemma supp (p : P) : supporters I' (σ p) = supporters I p := by
  unfold supporters; simp [happ]

lemma cs (S : Finset P) : costSet I' (S.map σ.toEmbedding) = costSet I S := by
  unfold costSet; rw [Finset.sum_map]; exact Finset.sum_congr rfl fun p _ => hcost p

lemma aff (B : ℝ) (S : Finset P) (p : P) :
    AffordableAt I' B (S.map σ.toEmbedding) (σ p) ↔ AffordableAt I B S p := by
  unfold AffordableAt
  rw [mem_map σ, cs I I' σ happ hcost, hcost]

lemma aff' (B : ℝ) (S : Finset P) (q : P) :
    AffordableAt I' B (S.map σ.toEmbedding) q ↔ AffordableAt I B S (σ.symm q) := by
  rw [← aff I I' σ happ hcost]; simp

lemma exh (B : ℝ) (S : Finset P) :
    ExhaustiveAt I' B (S.map σ.toEmbedding) ↔ ExhaustiveAt I B S := by
  unfold ExhaustiveAt
  constructor
  · intro h p hp
    have := h (σ p) (by rwa [mem_map σ])
    rwa [cs I I' σ happ hcost, hcost] at this
  · intro h q hq
    have hq' : σ.symm q ∉ S := by rw [← mem_map σ S]; simpa using hq
    have := h _ hq'
    rw [← cs I I' σ happ hcost, ← hcost] at this
    simpa using this

lemma phrag_fwd (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenRun I B ℓ S ℓf T) :
    SeqPhragmenRun I' B ℓ (S.map σ.toEmbedding) ℓf (T.map σ.toEmbedding) := by
  induction h with
  | stop ℓ S hstop =>
      refine SeqPhragmenRun.stop _ _ ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' σ happ hcost B S).2 h)
      · right; intro q hq
        have := h _ ((aff' I I' σ happ hcost B S q).1 hq)
        rw [← supp I I' σ happ hcost] at this; simpa using this
  | step ℓ S ℓf T p t haff ht hmin _ ih =>
      refine SeqPhragmenRun.step _ _ _ _ (σ p) t ((aff I I' σ happ hcost B S p).2 haff)
        ?_ ?_ ?_
      · unfold phragmenEarned at ht ⊢; rw [supp I I' σ happ hcost, hcost]; exact ht
      · intro q hq u hu
        have := hmin _ ((aff' I I' σ happ hcost B S q).1 hq) u hu
        unfold phragmenEarned at this ⊢
        rw [← supp I I' σ happ hcost, ← hcost] at this; simpa using this
      · have e : phragmenUpdate I' ℓ (σ p) t = phragmenUpdate I ℓ p t := by
          unfold phragmenUpdate; rw [supp I I' σ happ hcost]
        rw [e, ← map_insert σ]; exact ih

lemma bosaff (b : Fin n → ℝ) (p : P) (α ρ : ℝ) :
    BOSAffordable I' b (σ p) α ρ ↔ BOSAffordable I b p α ρ := by
  unfold BOSAffordable; rw [supp I I' σ happ hcost, hcost]

lemma bos_fwd (B : ℝ) (b : Fin n → ℝ) (S : Finset P) (bf : Fin n → ℝ) (T : Finset P)
    (h : BOSRun I B b S bf T) :
    BOSRun I' B b (S.map σ.toEmbedding) bf (T.map σ.toEmbedding) := by
  induction h with
  | stop b S hstop =>
      refine BOSRun.stop _ _ ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' σ happ hcost B S).2 h)
      · right; intro q hq i hi
        refine h _ ((aff' I I' σ happ hcost B S q).1 hq) i ?_
        rw [← supp I I' σ happ hcost]; simpa using hi
  | step b S bf T p α ρ haff hbos hmin _ ih =>
      refine BOSRun.step _ _ _ _ (σ p) α ρ ((aff I I' σ happ hcost B S p).2 haff)
        ((bosaff I I' σ happ hcost b p α ρ).2 hbos) ?_ ?_
      · intro q α' ρ' hq hb
        refine hmin _ α' ρ' ((aff' I I' σ happ hcost B S q).1 hq) ?_
        rw [← bosaff I I' σ happ hcost]; simpa using hb
      · have e : bosUpdate I' b (σ p) ρ = bosUpdate I b p ρ := by
          unfold bosUpdate; rw [supp I I' σ happ hcost, hcost]
        rw [e, ← map_insert σ]; exact ih

lemma ejr_fwd (hbud : I'.budget = I.budget) (α : ℝ) (T : Finset P) (h : EJRPlus I α T) :
    EJRPlus I' α (T.map σ.toEmbedding) := by
  intro N' hN' q hq
  have hq' : σ.symm q ∈ commonApproved I N' \ T := by
    simp only [commonApproved, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq ⊢
    refine ⟨fun i hi => ?_, fun hT => hq.2 (by simpa using (mem_map σ T _).2 hT)⟩
    have := hq.1 i hi
    rw [happ] at this; simpa using this
  obtain ⟨i, hi, hlt⟩ := h N' hN' _ hq'
  refine ⟨i, hi, ?_⟩
  have hcs : costSatisfaction I' i (T.map σ.toEmbedding) = costSatisfaction I i T := by
    unfold costSatisfaction
    rw [happ, ← Finset.map_inter, cs I I' σ happ hcost]
  rw [hbud, hcs]
  have : I'.cost q = I.cost (σ.symm q) := by rw [← hcost]; simp
  rw [this]; exact hlt

end

end Neutral2

open Neutral2 in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p) (B : ℝ) (P₀ T : Finset P) :
    (∀ π : Fin n → ℝ, IsSeqPhragmenOutcome I B π P₀ T →
      IsSeqPhragmenOutcome I' B π (P₀.map σ.toEmbedding) (T.map σ.toEmbedding)) ∧
    (∀ b : Fin n → ℝ, IsBOSOutcome I B b P₀ T →
      IsBOSOutcome I' B b (P₀.map σ.toEmbedding) (T.map σ.toEmbedding)) ∧
    (I'.budget = I.budget → ∀ α : ℝ, EJRPlus I α T → EJRPlus I' α (T.map σ.toEmbedding)) :=
  ⟨fun π ⟨ℓf, h⟩ => ⟨ℓf, phrag_fwd I I' σ happ hcost B π P₀ ℓf T h⟩,
    fun b ⟨bf, h⟩ => ⟨bf, bos_fwd I I' σ happ hcost B b P₀ bf T h⟩,
    fun hbud α h => ejr_fwd I I' σ happ hcost hbud α T h⟩

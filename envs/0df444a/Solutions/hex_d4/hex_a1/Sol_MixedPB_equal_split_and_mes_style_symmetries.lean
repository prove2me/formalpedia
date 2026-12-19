-- Prove2me | solution 1 for MixedPB.equal_split_and_mes_style_symmetries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:30:29.648352+00:00
-- url     : https://prove2.me/submissions/58af2353-774e-476b-9347-1f2fe6b91f07

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

open MixedPB

namespace ESSym

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-! ### Anonymity -/

def pm (τ : Fin n ≃ Fin n) (x : MESStyleState n P) : MESStyleState n P :=
  ⟨x.processed, fun i => x.remaining (τ i), fun i => x.paid (τ i)⟩

section anon
variable (I I' : Instance n P) (τ : Fin n ≃ Fin n)
  (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
include happ

lemma mem_supp (p : P) (i : Fin n) : i ∈ supporters I' p ↔ τ i ∈ supporters I p := by
  unfold supporters; simp [happ]

lemma sum_supp (p : P) (g : Fin n → ℝ) :
    ∑ i ∈ supporters I' p, g (τ i) = ∑ j ∈ supporters I p, g j := by
  unfold supporters
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [happ]
  exact Equiv.sum_comp τ (fun j => if p ∈ I.approvals j then g j else 0)

lemma supp_card (p : P) : (supporters I' p).card = (supporters I p).card := by
  have := sum_supp I I' τ happ p (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

include hcost

lemma es_anon (P₀ : Finset P) (i : Fin n) :
    equalSplitPayment I' P₀ i = equalSplitPayment I P₀ (τ i) := by
  unfold equalSplitPayment
  rw [happ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [supp_card I I' τ happ p, hcost]

lemma step_anon (p : P) (x y : MESStyleState n P) (h : MESStyleStep I p x y) :
    MESStyleStep I' p (pm τ x) (pm τ y) := by
  obtain ⟨hp, hproc, h⟩ := h
  refine ⟨hp, hproc, ?_⟩
  have hsum : ∑ i ∈ supporters I' p, (pm τ x).remaining i =
      ∑ j ∈ supporters I p, x.remaining j :=
    sum_supp I I' τ happ p x.remaining
  rcases h with ⟨hc, ρ, hρ, hrem, hpaid⟩ | ⟨hc, hrem, hpaid⟩
  · left
    refine ⟨by rw [hsum, hcost]; exact hc, ρ, ?_, ?_, ?_⟩
    · obtain ⟨h0, hs⟩ := hρ
      refine ⟨h0, ?_⟩
      have := sum_supp I I' τ happ p (fun j => min (x.remaining j) (ρ * I.cost p))
      simp only [pm] at this ⊢
      rw [hcost, this, hs]
    · funext i; simp only [pm, hrem, mem_supp I I' τ happ, hcost]
    · funext i; simp only [pm, hpaid, mem_supp I I' τ happ, hcost]
  · right
    refine ⟨by rw [hsum, hcost]; exact hc, ?_, ?_⟩
    · funext i; simp only [pm, hrem, mem_supp I I' τ happ]
    · funext i; simp only [pm, hpaid, mem_supp I I' τ happ]

lemma run_anon (x y : MESStyleState n P) (h : MESStyleRun I x y) :
    MESStyleRun I' (pm τ x) (pm τ y) := by
  induction h with
  | refl x => exact MESStyleRun.refl _
  | step x y z p hs _ ih => exact MESStyleRun.step _ _ _ p (step_anon I I' τ happ hcost p x y hs) ih

lemma mesStyle_anon (B : ℝ) (P₀ : Finset P) (π : Fin n → ℝ) (h : IsMESStylePayment I B P₀ π) :
    IsMESStylePayment I' B P₀ (fun i => π (τ i)) := by
  obtain ⟨x, hx, hproc, hpaid⟩ := h
  refine ⟨pm τ x, ?_, hproc, by simp [pm, hpaid]⟩
  have := run_anon I I' τ happ hcost _ _ hx
  have e : pm τ (mesStyleStart B : MESStyleState n P) = mesStyleStart B := rfl
  rwa [e] at this

end anon

/-! ### Neutrality -/

def tr (σ : P ≃ P) (x : MESStyleState n P) : MESStyleState n P :=
  ⟨x.processed.map σ.toEmbedding, x.remaining, x.paid⟩

section neutral
variable (I I' : Instance n P) (σ : P ≃ P)
  (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
  (hcost : ∀ p, I'.cost (σ p) = I.cost p)
include happ

lemma nsupp (p : P) : supporters I' (σ p) = supporters I p := by
  unfold supporters; simp [happ]

include hcost

lemma es_neutral (P₀ : Finset P) (i : Fin n) :
    equalSplitPayment I' (P₀.map σ.toEmbedding) i = equalSplitPayment I P₀ i := by
  unfold equalSplitPayment
  rw [happ, ← Finset.map_inter, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Equiv.coe_toEmbedding]
  rw [nsupp I I' σ happ p, hcost]

lemma step_neutral (p : P) (x y : MESStyleState n P) (h : MESStyleStep I p x y) :
    MESStyleStep I' (σ p) (tr σ x) (tr σ y) := by
  obtain ⟨hp, hproc, h⟩ := h
  refine ⟨by simpa [tr] using hp, by simp [tr, hproc, Finset.map_insert], ?_⟩
  unfold MESRate at h ⊢
  simp only [tr, nsupp I I' σ happ p, hcost]
  exact h

lemma run_neutral (x y : MESStyleState n P) (h : MESStyleRun I x y) :
    MESStyleRun I' (tr σ x) (tr σ y) := by
  induction h with
  | refl x => exact MESStyleRun.refl _
  | step x y z p hs _ ih =>
      exact MESStyleRun.step _ _ _ (σ p) (step_neutral I I' σ happ hcost p x y hs) ih

lemma mesStyle_neutral (B : ℝ) (P₀ : Finset P) (π : Fin n → ℝ)
    (h : IsMESStylePayment I B P₀ π) :
    IsMESStylePayment I' B (P₀.map σ.toEmbedding) π := by
  obtain ⟨x, hx, hproc, hpaid⟩ := h
  refine ⟨tr σ x, ?_, by simp [tr, hproc], by simp [tr, hpaid]⟩
  have := run_neutral I I' σ happ hcost _ _ hx
  have e : tr σ (mesStyleStart B : MESStyleState n P) = mesStyleStart B := by
    simp [tr, mesStyleStart]
  rwa [e] at this

end neutral

/-! ### Change of currency -/

def sc (s : ℝ) (x : MESStyleState n P) : MESStyleState n P :=
  ⟨x.processed, fun i => s * x.remaining i, fun i => s * x.paid i⟩

section currency
variable (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
  (hcost : ∀ p, I'.cost p = s * I.cost p)
include happ

lemma csupp (p : P) : supporters I' p = supporters I p := by
  unfold supporters; rw [happ]

include hcost

lemma es_currency (P₀ : Finset P) (i : Fin n) :
    equalSplitPayment I' P₀ i = s * equalSplitPayment I P₀ i := by
  unfold equalSplitPayment
  rw [happ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [csupp I I' happ p, hcost, mul_div_assoc]

include hs

lemma step_currency (p : P) (x y : MESStyleState n P) (h : MESStyleStep I p x y) :
    MESStyleStep I' p (sc s x) (sc s y) := by
  obtain ⟨hp, hproc, h⟩ := h
  refine ⟨hp, hproc, ?_⟩
  have hsum : ∑ i ∈ supporters I' p, (sc s x).remaining i =
      s * ∑ j ∈ supporters I p, x.remaining j := by
    simp only [sc, csupp I I' happ p, Finset.mul_sum]
  have hmin : ∀ (ρ : ℝ) (i : Fin n), min (s * x.remaining i) (ρ * I'.cost p) =
      s * min (x.remaining i) (ρ * I.cost p) := by
    intro ρ i
    rw [hcost, show ρ * (s * I.cost p) = s * (ρ * I.cost p) by ring,
      mul_min_of_nonneg _ _ hs.le]
  rcases h with ⟨hc, ρ, hρ, hrem, hpaid⟩ | ⟨hc, hrem, hpaid⟩
  · left
    refine ⟨by rw [hsum, hcost]; exact mul_le_mul_of_nonneg_left hc hs.le, ρ, ?_, ?_, ?_⟩
    · obtain ⟨h0, hsm⟩ := hρ
      refine ⟨h0, ?_⟩
      show ∑ i ∈ supporters I' p, min (s * x.remaining i) (ρ * I'.cost p) = I'.cost p
      rw [csupp I I' happ p]
      simp only [hmin]
      rw [← Finset.mul_sum, hcost]
      simp only at hsm
      rw [hsm]
    · funext i; simp only [sc, hrem, csupp I I' happ p, hmin]
      split_ifs <;> ring
    · funext i; simp only [sc, hpaid, csupp I I' happ p, hmin]
      split_ifs <;> ring
  · right
    refine ⟨by rw [hsum, hcost]; exact mul_lt_mul_of_pos_left hc hs, ?_, ?_⟩
    · funext i; simp only [sc, hrem, csupp I I' happ p]
      split_ifs <;> ring
    · funext i; simp only [sc, hpaid, csupp I I' happ p]
      split_ifs <;> ring

lemma run_currency (x y : MESStyleState n P) (h : MESStyleRun I x y) :
    MESStyleRun I' (sc s x) (sc s y) := by
  induction h with
  | refl x => exact MESStyleRun.refl _
  | step x y z p hst _ ih =>
      exact MESStyleRun.step _ _ _ p (step_currency I I' s hs happ hcost p x y hst) ih

lemma mesStyle_currency (B : ℝ) (P₀ : Finset P) (π : Fin n → ℝ)
    (h : IsMESStylePayment I B P₀ π) :
    IsMESStylePayment I' (s * B) P₀ (fun i => s * π i) := by
  obtain ⟨x, hx, hproc, hpaid⟩ := h
  refine ⟨sc s x, ?_, hproc, by simp [sc, hpaid]⟩
  have := run_currency I I' s hs happ hcost _ _ hx
  have e : sc s (mesStyleStart B : MESStyleState n P) = mesStyleStart (s * B) := by
    simp only [sc, mesStyleStart, mul_zero, MESStyleState.mk.injEq, true_and, and_true]
    funext i; ring
  rwa [e] at this

end currency

end ESSym

open ESSym in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] :
    (∀ (I I' : Instance n P) (τ : Fin n ≃ Fin n),
      (∀ i, I'.approvals i = I.approvals (τ i)) → I'.cost = I.cost →
      (∀ P₀ i, equalSplitPayment I' P₀ i = equalSplitPayment I P₀ (τ i)) ∧
      ∀ (B : ℝ) (P₀ : Finset P) (π : Fin n → ℝ),
        IsMESStylePayment I B P₀ π → IsMESStylePayment I' B P₀ (fun i => π (τ i))) ∧
    (∀ (I I' : Instance n P) (σ : P ≃ P),
      (∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding) →
      (∀ p, I'.cost (σ p) = I.cost p) →
      (∀ P₀ i, equalSplitPayment I' (P₀.map σ.toEmbedding) i = equalSplitPayment I P₀ i) ∧
      ∀ (B : ℝ) (P₀ : Finset P) (π : Fin n → ℝ),
        IsMESStylePayment I B P₀ π → IsMESStylePayment I' B (P₀.map σ.toEmbedding) π) ∧
    (∀ (I I' : Instance n P) (s : ℝ), 0 < s → I'.approvals = I.approvals →
      (∀ p, I'.cost p = s * I.cost p) →
      (∀ P₀ i, equalSplitPayment I' P₀ i = s * equalSplitPayment I P₀ i) ∧
      ∀ (B : ℝ) (P₀ : Finset P) (π : Fin n → ℝ),
        IsMESStylePayment I B P₀ π → IsMESStylePayment I' (s * B) P₀ (fun i => s * π i)) :=
  ⟨fun I I' τ happ hcost => ⟨es_anon I I' τ happ hcost, mesStyle_anon I I' τ happ hcost⟩,
    fun I I' σ happ hcost => ⟨es_neutral I I' σ happ hcost, mesStyle_neutral I I' σ happ hcost⟩,
    fun I I' s hs happ hcost =>
      ⟨es_currency I I' s happ hcost, mesStyle_currency I I' s hs happ hcost⟩⟩

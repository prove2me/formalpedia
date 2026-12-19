-- Prove2me | solution 1 for MixedPB.efficiency_ejr_variants_and_original_phragmen_invariant_under_change_of_currency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:24:01.106471+00:00
-- url     : https://prove2.me/submissions/2e174425-3283-4480-9fbb-b22cc3cf20a7

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal

set_option autoImplicit false

open MixedPB

namespace AxCurrency

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

section
variable (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
  (hcost : ∀ p, I'.cost p = s * I.cost p)
include hs happ hcost

omit hs hcost in
lemma supp (p : P) : supporters I' p = supporters I p := by
  unfold supporters; rw [happ]

omit hs happ in
lemma cs (S : Finset P) : costSet I' S = s * costSet I S := by
  unfold costSet; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => hcost p

omit hs in
lemma csat (i : Fin n) (S : Finset P) :
    costSatisfaction I' i S = s * costSatisfaction I i S := by
  unfold costSatisfaction; rw [happ, cs I I' s hcost]

omit hs in
lemma welf (S : Finset P) : welfare I' S = s * welfare I S := by
  unfold welfare; simp only [csat I I' s happ hcost]; rw [Finset.mul_sum]

omit hs hcost in
lemma common (N' : Finset (Fin n)) : commonApproved I' N' = commonApproved I N' := by
  unfold commonApproved; rw [happ]

lemma thr (hbud : I'.budget = s * I.budget) (α c : ℝ) :
    α * c * I'.budget / (n : ℝ) = s * (α * c * I.budget / (n : ℝ)) := by
  rw [hbud]; ring

lemma coh (hbud : I'.budget = s * I.budget) (α : ℝ) (N' : Finset (Fin n)) (T : Finset P) :
    IsCohesive I' α N' T ↔ IsCohesive I α N' T := by
  unfold IsCohesive
  rw [common I I' happ, cs I I' s hcost, thr I I' s hs happ hcost hbud,
    mul_le_mul_iff_of_pos_left hs]

lemma eff_fwd (B : ℝ) (T : Finset P) (h : EfficientUpToOne I B T) :
    EfficientUpToOne I' (s * B) T := by
  unfold EfficientUpToOne FeasibleAt at *
  rcases h with h | ⟨p, hp, h⟩
  · left; intro Q hQ
    rw [cs I I' s hcost, mul_le_mul_iff_of_pos_left hs] at hQ
    rw [welf I I' s happ hcost, welf I I' s happ hcost]
    exact mul_le_mul_of_nonneg_left (h Q hQ) hs.le
  · right; refine ⟨p, hp, fun Q hQ => ?_⟩
    rw [cs I I' s hcost, mul_le_mul_iff_of_pos_left hs] at hQ
    rw [welf I I' s happ hcost, welf I I' s happ hcost]
    exact mul_le_mul_of_nonneg_left (h Q hQ) hs.le

lemma ejrk_plus_fwd (hbud : I'.budget = s * I.budget) (α : ℝ) (k : ℕ) (T : Finset P)
    (h : EJRPlusK I α k T) : EJRPlusK I' α k T := by
  intro N' hN' Q hQ hk
  rw [common I I' happ] at hQ
  obtain ⟨i, hi, hlt⟩ := h N' hN' Q hQ hk
  refine ⟨i, hi, ?_⟩
  rw [thr I I' s hs happ hcost hbud, csat I I' s happ hcost, cs I I' s hcost, ← mul_add]
  exact mul_lt_mul_of_pos_left hlt hs

lemma ejr_fwd (hbud : I'.budget = s * I.budget) (α : ℝ) (Ps : Finset P) (h : EJR I α Ps) :
    EJR I' α Ps := by
  intro N' T hc
  rw [coh I I' s hs happ hcost hbud] at hc
  rcases h N' T hc with h1 | ⟨i, hi, hle⟩
  · exact Or.inl h1
  · refine Or.inr ⟨i, hi, ?_⟩
    rw [cs I I' s hcost, csat I I' s happ hcost]
    exact mul_le_mul_of_nonneg_left hle hs.le

lemma ejr1_fwd (hbud : I'.budget = s * I.budget) (α : ℝ) (Ps : Finset P) (h : EJR1 I α Ps) :
    EJR1 I' α Ps := by
  intro N' T hc
  rw [coh I I' s hs happ hcost hbud] at hc
  rcases h N' T hc with h1 | ⟨i, hi, p, hp, hlt⟩
  · exact Or.inl h1
  · refine Or.inr ⟨i, hi, p, by rw [happ]; exact hp, ?_⟩
    rw [cs I I' s hcost, csat I I' s happ hcost, hcost, ← mul_add]
    exact mul_lt_mul_of_pos_left hlt hs

lemma ejrk_fwd (hbud : I'.budget = s * I.budget) (α : ℝ) (k : ℕ) (Ps : Finset P)
    (h : EJRk I α k Ps) : EJRk I' α k Ps := by
  intro N' T hc
  rw [coh I I' s hs happ hcost hbud] at hc
  rcases h N' T hc with h1 | ⟨i, hi, Q, hQ, hk, hlt⟩
  · exact Or.inl h1
  · refine Or.inr ⟨i, hi, Q, by rw [happ]; exact hQ, hk, ?_⟩
    rw [cs I I' s hcost, cs I I' s hcost, csat I I' s happ hcost, ← mul_add]
    exact mul_lt_mul_of_pos_left hlt hs

omit happ in
lemma aff (B : ℝ) (S : Finset P) (p : P) :
    AffordableAt I' (s * B) S p ↔ AffordableAt I B S p := by
  unfold AffordableAt
  rw [cs I I' s hcost, hcost, ← mul_add, mul_le_mul_iff_of_pos_left hs]

omit happ in
lemma exh (B : ℝ) (S : Finset P) : ExhaustiveAt I' (s * B) S ↔ ExhaustiveAt I B S := by
  unfold ExhaustiveAt
  simp only [cs I I' s hcost, hcost, ← mul_add, mul_lt_mul_iff_of_pos_left hs]

omit hs hcost in
lemma earned (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    phragmenEarnedOrig I' (fun i => s * ℓ i) p (s * t) = s * phragmenEarnedOrig I ℓ p t := by
  unfold phragmenEarnedOrig
  rw [supp I I' happ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit hs hcost in
lemma update (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    phragmenUpdateOrig I' (fun i => s * ℓ i) p (s * t) =
      fun i => s * phragmenUpdateOrig I ℓ p t i := by
  unfold phragmenUpdateOrig
  funext i
  rw [supp I I' happ]
  split_ifs <;> rfl

lemma orig_fwd (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenOrigRun I B ℓ S ℓf T) :
    SeqPhragmenOrigRun I' (s * B) (fun i => s * ℓ i) S (fun i => s * ℓf i) T := by
  induction h with
  | stop ℓ S hstop =>
      refine SeqPhragmenOrigRun.stop _ S ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' s hs hcost B S).2 h)
      · right; intro q hq
        rw [supp I I' happ]; exact h q ((aff I I' s hs hcost B S q).1 hq)
  | step ℓ S ℓf T p t haff ht hmin _ ih =>
      refine SeqPhragmenOrigRun.step _ S _ T p (s * t) ((aff I I' s hs hcost B S p).2 haff)
        ?_ ?_ ?_
      · rw [earned I I' s happ, ht, hcost]
      · intro q hq u hu
        have hu' : u / s < t := by rw [div_lt_iff₀ hs]; linarith
        have := hmin q ((aff I I' s hs hcost B S q).1 hq) (u / s) hu'
        have e := earned I I' s happ ℓ q (u / s)
        rw [mul_div_cancel₀ u hs.ne'] at e
        rw [e, hcost]
        exact mul_lt_mul_of_pos_left this hs
      · rw [update I I' s happ]; exact ih

end

end AxCurrency

open AxCurrency in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
    (hcost : ∀ p, I'.cost p = s * I.cost p) (T : Finset P) :
    (∀ B : ℝ, EfficientUpToOne I' (s * B) T ↔ EfficientUpToOne I B T) ∧
    (∀ (B : ℝ) (ℓ ℓf : Fin n → ℝ) (P₀ : Finset P),
      SeqPhragmenOrigRun I' (s * B) (fun i => s * ℓ i) P₀ (fun i => s * ℓf i) T ↔
        SeqPhragmenOrigRun I B ℓ P₀ ℓf T) ∧
    (I'.budget = s * I.budget → ∀ (α : ℝ) (k : ℕ),
      (EJRPlusK I' α k T ↔ EJRPlusK I α k T) ∧
      (EJR I' α T ↔ EJR I α T) ∧
      (EJR1 I' α T ↔ EJR1 I α T) ∧
      (EJRk I' α k T ↔ EJRk I α k T)) := by
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have hcost' : ∀ p, I.cost p = s⁻¹ * I'.cost p := by
    intro p; rw [hcost]; field_simp
  have hB : ∀ B : ℝ, s⁻¹ * (s * B) = B := by intro B; field_simp
  have hf : ∀ f : Fin n → ℝ, (fun i => s⁻¹ * (fun i => s * f i) i) = f := by
    intro f; funext i; simp only; field_simp
  refine ⟨fun B => ⟨fun h => ?_, eff_fwd I I' s hs happ hcost B T⟩,
    fun B ℓ ℓf P₀ => ⟨fun h => ?_, orig_fwd I I' s hs happ hcost B ℓ P₀ ℓf T⟩,
    fun hbud α k => ?_⟩
  · have := eff_fwd I' I s⁻¹ hs' happ.symm hcost' (s * B) T h
    rwa [hB] at this
  · have := orig_fwd I' I s⁻¹ hs' happ.symm hcost' (s * B) _ P₀ _ T h
    rwa [hB, hf, hf] at this
  · have hbud' : I.budget = s⁻¹ * I'.budget := by rw [hbud]; field_simp
    exact ⟨⟨ejrk_plus_fwd I' I s⁻¹ hs' happ.symm hcost' hbud' α k T,
        ejrk_plus_fwd I I' s hs happ hcost hbud α k T⟩,
      ⟨ejr_fwd I' I s⁻¹ hs' happ.symm hcost' hbud' α T,
        ejr_fwd I I' s hs happ hcost hbud α T⟩,
      ⟨ejr1_fwd I' I s⁻¹ hs' happ.symm hcost' hbud' α T,
        ejr1_fwd I I' s hs happ hcost hbud α T⟩,
      ⟨ejrk_fwd I' I s⁻¹ hs' happ.symm hcost' hbud' α k T,
        ejrk_fwd I I' s hs happ hcost hbud α k T⟩⟩

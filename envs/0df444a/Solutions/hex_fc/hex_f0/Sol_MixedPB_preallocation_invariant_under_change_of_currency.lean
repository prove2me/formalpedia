-- Prove2me | solution 1 for MixedPB.preallocation_invariant_under_change_of_currency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:49:13.95963+00:00
-- url     : https://prove2.me/submissions/ff9a720e-9474-4431-a97b-30c46c8c0e3a

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

namespace Currency3

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma me (s : ℝ) (hs : 0 < s) (π b : Fin n → ℝ) (L : ℝ) :
    IsMinimumEndowment (fun i => s * π i) (fun i => s * b i) (s * L) ↔
      IsMinimumEndowment π b L := by
  unfold IsMinimumEndowment
  simp only [← mul_add, mul_le_mul_iff_of_pos_left hs, mul_right_inj' hs.ne']

lemma me' (s : ℝ) (hs : 0 < s) (π b' : Fin n → ℝ) (L' : ℝ) :
    IsMinimumEndowment (fun i => s * π i) b' L' ↔
      IsMinimumEndowment π (fun i => b' i / s) (L' / s) := by
  rw [← me s hs π (fun i => b' i / s) (L' / s), mul_div_cancel₀ L' hs.ne']
  have : (fun i => s * (b' i / s)) = b' := by funext i; field_simp
  rw [this]

section
variable (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (hbud : I'.budget = s * I.budget)
include hs hbud

lemma bp (α : ℝ) (b : Fin n → ℝ) :
    BudgetProfile I' α (fun i => s * b i) ↔ BudgetProfile I α b := by
  unfold BudgetProfile
  rw [← Finset.mul_sum, hbud, show α * (s * I.budget) = s * (α * I.budget) by ring,
    mul_right_inj' hs.ne']
  simp only [mul_nonneg_iff_of_pos_left hs]

lemma reb_fwd (α : ℝ) (π b : Fin n → ℝ) (h : IsRebalanced I α π b) :
    IsRebalanced I' α (fun i => s * π i) (fun i => s * b i) := by
  obtain ⟨hb, L, hL, hmax⟩ := h
  refine ⟨(bp I I' s hs hbud α b).2 hb, s * L, (me s hs π b L).2 hL, fun b' L' hb' hL' => ?_⟩
  have hb'' : BudgetProfile I α (fun i => b' i / s) := by
    rw [← bp I I' s hs hbud α]
    have : (fun i => s * (b' i / s)) = b' := by funext i; field_simp
    rw [this]; exact hb'
  have := hmax _ _ hb'' ((me' s hs π b' L').1 hL')
  rw [div_le_iff₀ hs] at this
  linarith

end

end Currency3

open Currency3 in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (hbud : I'.budget = s * I.budget)
    (hcost : ∀ p, I'.cost p = s * I.cost p) (P₀ : Finset P) (α αM : ℝ)
    (π b : Fin n → ℝ) :
    (PaymentFeasible I' P₀ (fun i => s * π i) ↔ PaymentFeasible I P₀ π) ∧
    (IsRebalanced I' α (fun i => s * π i) (fun i => s * b i) ↔ IsRebalanced I α π b) ∧
    (IsPreallocationProfile I' P₀ α (fun i => s * π i) (fun i => s * b i) ↔
      IsPreallocationProfile I P₀ α π b) ∧
    (IsMinimumVoterBudgetShare I' (fun i => s * π i) (fun i => s * b i) αM ↔
      IsMinimumVoterBudgetShare I π b αM) := by
  have hpf : PaymentFeasible I' P₀ (fun i => s * π i) ↔ PaymentFeasible I P₀ π := by
    unfold PaymentFeasible
    have hc : costSet I' P₀ = s * costSet I P₀ := by
      unfold costSet; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => hcost p
    rw [← Finset.mul_sum, hc, mul_le_mul_iff_of_pos_left hs]
    simp only [mul_nonneg_iff_of_pos_left hs]
  have hreb : IsRebalanced I' α (fun i => s * π i) (fun i => s * b i) ↔ IsRebalanced I α π b := by
    refine ⟨fun h => ?_, reb_fwd I I' s hs hbud α π b⟩
    have hs' : 0 < s⁻¹ := inv_pos.2 hs
    have hbud' : I.budget = s⁻¹ * I'.budget := by rw [hbud]; field_simp
    have := reb_fwd I' I s⁻¹ hs' hbud' α _ _ h
    have hf : ∀ f : Fin n → ℝ, (fun i => s⁻¹ * (fun i => s * f i) i) = f := by
      intro f; funext i; simp only; field_simp
    rwa [hf, hf] at this
  refine ⟨hpf, hreb, ?_, ?_⟩
  · unfold IsPreallocationProfile
    rw [hpf, hreb]
  · unfold IsMinimumVoterBudgetShare
    constructor
    · rintro ⟨L', hL', hα⟩
      refine ⟨L' / s, ?_, ?_⟩
      · have := (me s hs π b (L' / s)).1
        rw [mul_div_cancel₀ L' hs.ne'] at this
        exact this hL'
      · rw [hα, hbud]; field_simp
    · rintro ⟨L, hL, hα⟩
      refine ⟨s * L, (me s hs π b L).2 hL, ?_⟩
      rw [hα, hbud]; field_simp

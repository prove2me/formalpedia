-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_fAlphaBeta_regions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:23:09.472908+00:00
-- url     : https://prove2.me/submissions/4a9a18b9-cf41-4378-aa42-1d8db17d1885

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_99.hex_c5.Def_PriorAgnosticAgg_fAlphaBeta
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_95.hex_01.Thm_PriorAgnosticAgg_RegGen_fAlpha_eq_quarter_iff
import Theorems.hex_32.hex_dc.Thm_PriorAgnosticAgg_RegGen_fAlphaBeta_gt_quarter
import Theorems.hex_04.hex_4f.Thm_PriorAgnosticAgg_RegGen_fAlphaBeta_low_eq
import Theorems.hex_ca.hex_d8.Thm_PriorAgnosticAgg_RegGen_fAlphaBeta_single_iff

universe u

namespace PriorAgnosticAgg

namespace FABD

lemma diag_eq (α : ℝ) : fAlphaBeta α α = fAlpha α := by
  funext x₁ x₂; rfl

lemma reg01_le_gen (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

lemma reg01_ge_quarter (f : ℝ → ℝ → ℝ) :
    ((1 / 4 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_trans ?_ (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).1
  rw [EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg (f (1 / 2) (1 / 2) - 1 / 2)]

/-- Transfer: a general-minimax aggregator is minimax in the two-expert model. -/
lemma reg01_of_gen (f : ℝ → ℝ → ℝ) (h : RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) :=
  le_antisymm ((reg01_le_gen.{u} f).trans h.le) (reg01_ge_quarter.{u} f)

end FABD

/-- **Equal weights recover the log-odds family.** For `α ≥ 0`, the weighted log-odds aggregator with
equal weights `f_{α,α}` (which is `f_α`) is general-minimax iff `α ≤ 1`, i.e. iff `α + β ≤ 2`. -/
theorem RegGen_fAlphaBeta_diag_iff_aux (α : ℝ) (hα : 0 ≤ α) :
    RegGen.{u} (fAlphaBeta α α) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 1 := by
  rw [FABD.diag_eq]
  exact RegGen_fAlpha_eq_quarter_iff.{u} α hα

/-- **Weighted log-odds pooling in the two-expert model.** With known states `{0,1}`:
1. `α, β ≥ 0`, `α + β ≤ 1` ⇒ `f_{α,β}` is minimax;
2. `f_{α,0}` and `f_{0,α}` (`α ≥ 0`) are minimax iff `α ≤ 2`;
3. `f_{α,α}` (`α ≥ 0`) is minimax iff `α ≤ 1`;
4. `α + β > 2` ⇒ the worst-case regret exceeds `1/4`. -/
theorem Reg01_fAlphaBeta_regions_aux :
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β ≤ 1 →
      Reg.{u} (fAlphaBeta α β) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ α : ℝ, 0 ≤ α →
      (Reg.{u} (fAlphaBeta α 0) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2) ∧
      (Reg.{u} (fAlphaBeta 0 α) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2)) ∧
    (∀ α : ℝ, 0 ≤ α →
      (Reg.{u} (fAlphaBeta α α) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 1)) ∧
    (∀ α β : ℝ, 2 < α + β →
      ((1 / 4 : ℝ) : EReal) < Reg.{u} (fAlphaBeta α β) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)) := by
  -- generic iff transfer: if RegGen = 1/4 ↔ P and ¬P ⇒ Reg01 > 1/4, then Reg01 = 1/4 ↔ P
  have tr : ∀ (f : ℝ → ℝ → ℝ) (P : Prop), (RegGen.{u} f = ((1 / 4 : ℝ) : EReal) ↔ P) →
      (¬ P → ((1 / 4 : ℝ) : EReal) < Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)) →
      (Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ P) := by
    intro f P hiff hgt
    constructor
    · intro h
      by_contra hc
      have := hgt hc
      rw [h] at this
      exact lt_irrefl _ this
    · intro hP
      exact FABD.reg01_of_gen.{u} f (hiff.2 hP)
  refine ⟨fun α β ha hb h => FABD.reg01_of_gen.{u} _ (RegGen_fAlphaBeta_low_eq.{u} α β ha hb h),
    fun α ha => ⟨?_, ?_⟩, fun α ha => ?_, fun α β h => (RegGen_fAlphaBeta_gt_quarter.{u} α β h).1⟩
  · exact tr _ _ (RegGen_fAlphaBeta_single_iff.{u} α ha).1
      (fun hc => (RegGen_fAlphaBeta_gt_quarter.{u} α 0 (by push Not at hc; linarith)).1)
  · exact tr _ _ (RegGen_fAlphaBeta_single_iff.{u} α ha).2
      (fun hc => (RegGen_fAlphaBeta_gt_quarter.{u} 0 α (by push Not at hc; linarith)).1)
  · exact tr _ _ (RegGen_fAlphaBeta_diag_iff_aux.{u} α ha)
      (fun hc => (RegGen_fAlphaBeta_gt_quarter.{u} α α (by push Not at hc; linarith)).1)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β ≤ 1 →
      Reg.{u} (fAlphaBeta α β) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ α : ℝ, 0 ≤ α →
      (Reg.{u} (fAlphaBeta α 0) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2) ∧
      (Reg.{u} (fAlphaBeta 0 α) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2)) ∧
    (∀ α : ℝ, 0 ≤ α →
      (Reg.{u} (fAlphaBeta α α) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 1)) ∧
    (∀ α β : ℝ, 2 < α + β →
      ((1 / 4 : ℝ) : EReal) < Reg.{u} (fAlphaBeta α β) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)) :=
  Reg01_fAlphaBeta_regions_aux.{u}

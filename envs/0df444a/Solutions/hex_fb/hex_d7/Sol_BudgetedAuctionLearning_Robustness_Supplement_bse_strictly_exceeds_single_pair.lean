-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.Supplement.bse_strictly_exceeds_single_pair
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:50:48.022166+00:00
-- url     : https://prove2.me/submissions/44ae910b-29be-4310-b10a-6c56f1391a73

import Mathlib
import Definitions.hex_b2.hex_29.Def_BudgetedAuctionLearning_Robustness_Supplement_BudgetedGame

section
open MeasureTheory
open scoped Matrix

namespace BudgetedAuctionLearning.Robustness.Supplement
namespace Dev.Supp

noncomputable def game : BudgetedGame 2 2 where
  UO := !![10, 0; 0, 0]
  UL := !![1, 0; 0, 1]
  P := !![1, 1; 0, 0]

lemma mem_simplex2 (y : Fin 2 → ℝ) : y ∈ stdSimplex ℝ (Fin 2) ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1 := by
  simp [stdSimplex, Fin.sum_univ_two, Fin.forall_fin_two, and_assoc]

lemma util_eq (x y : Fin 2 → ℝ) : game.util x y = 10 * x 0 * y 0 := by
  simp [BudgetedGame.util, game, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

lemma pay_eq (x y : Fin 2 → ℝ) : game.pay x y = x 0 * (y 0 + y 1) := by
  simp [BudgetedGame.pay, game, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

lemma mem_BR (x y : Fin 2 → ℝ) : y ∈ game.BR x ↔
    y ∈ stdSimplex ℝ (Fin 2) ∧ ∀ y' ∈ stdSimplex ℝ (Fin 2), x 0 * y' 0 + x 1 * y' 1 ≤ x 0 * y 0 + x 1 * y 1 := by
  simp [BudgetedGame.BR, LearnVsOpt.BR, game, dotProduct, Matrix.vecMul, Fin.sum_univ_two]

lemma se_le (ρ : ℝ) (hρ : ρ = 1/4) : game.SE ρ ≤ 0 := by
  unfold BudgetedGame.SE
  refine iSup₂_le fun p hp => ?_
  obtain ⟨hx, hy, hpay⟩ := hp
  rw [mem_BR] at hy
  rw [mem_simplex2] at hx
  obtain ⟨hy', hbr⟩ := hy
  rw [mem_simplex2] at hy'
  rw [pay_eq, hρ] at hpay
  have h1 := hbr ![0, 1] ((mem_simplex2 _).mpr (by simp))
  simp at h1
  have hy0 : p.2 0 = 0 := by
    have hs : p.2 0 + p.2 1 = 1 := hy'.2.2
    rw [hs, mul_one] at hpay
    have hy1 : p.2 1 = 1 - p.2 0 := by linarith
    rw [hy1] at h1
    have : (p.1 1 - p.1 0) * p.2 0 ≤ 0 := by nlinarith
    have hpos : 0 < p.1 1 - p.1 0 := by linarith [hx.2.2]
    by_contra hne
    have : 0 < p.2 0 := lt_of_le_of_ne hy'.1 (Ne.symm hne)
    nlinarith
  rw [util_eq, hy0]; simp

noncomputable def pt (a b : Fin 2) : OptMixed 2 × LearnMixed 2 :=
  (⟨Pi.single a 1, by rw [mem_simplex2]; fin_cases a <;> simp⟩,
   ⟨Pi.single b 1, by rw [mem_simplex2]; fin_cases b <;> simp⟩)

noncomputable def nu : Measure (OptMixed 2 × LearnMixed 2) :=
  ENNReal.ofReal (1/4) • Measure.dirac (pt 0 0) + ENNReal.ofReal (3/4) • Measure.dirac (pt 1 1)

lemma nu_prob : IsProbabilityMeasure nu := by
  constructor
  have : ENNReal.ofReal (1/4) + ENNReal.ofReal (3/4) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  simpa [nu] using this

lemma nu_int (f : OptMixed 2 × LearnMixed 2 → ℝ) (hf : Continuous f) :
    ∫ p, f p ∂nu = (1/4) * f (pt 0 0) + (3/4) * f (pt 1 1) := by
  have hm : Measurable f := hf.measurable
  have i1 : Integrable f (Measure.dirac (pt 0 0)) := integrable_dirac enorm_lt_top
  have i2 : Integrable f (Measure.dirac (pt 1 1)) := integrable_dirac enorm_lt_top
  unfold nu
  rw [integral_add_measure (i1.smul_measure ENNReal.ofReal_ne_top) (i2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  simp

lemma nu_integrable (f : OptMixed 2 × LearnMixed 2 → ℝ) (hf : Continuous f) : Integrable f nu := by
  have hm : Measurable f := hf.measurable
  have i1 : Integrable f (Measure.dirac (pt 0 0)) := integrable_dirac enorm_lt_top
  have i2 : Integrable f (Measure.dirac (pt 1 1)) := integrable_dirac enorm_lt_top
  exact (i1.smul_measure ENNReal.ofReal_ne_top).add_measure (i2.smul_measure ENNReal.ofReal_ne_top)

lemma nu_support : ∀ p ∈ nu.support, p = pt 0 0 ∨ p = pt 1 1 := by
  intro p hp
  by_contra hne
  push Not at hne
  have hopen : IsOpen ({pt 0 0, pt 1 1}ᶜ : Set (OptMixed 2 × LearnMixed 2)) :=
    (Set.toFinite _).isClosed.isOpen_compl
  have hU : ({pt 0 0, pt 1 1}ᶜ : Set (OptMixed 2 × LearnMixed 2)) ∈ nhds p := by
    refine hopen.mem_nhds ?_
    simp [hne.1, hne.2]
  have h0 : nu ({pt 0 0, pt 1 1}ᶜ) = 0 := by
    simp [nu, Measure.dirac_apply' _ hopen.measurableSet]
  exact (Measure.notMem_support_iff_exists.mpr ⟨_, hU, h0⟩) hp

lemma c1 (i : Fin 2) : Continuous (fun p : OptMixed 2 × LearnMixed 2 => p.1.1 i) :=
  (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)

lemma c2 (i : Fin 2) : Continuous (fun p : OptMixed 2 × LearnMixed 2 => p.2.1 i) :=
  (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)

lemma util_cont : Continuous (fun p : OptMixed 2 × LearnMixed 2 => game.util p.1.1 p.2.1) := by
  simp only [util_eq]
  exact ((continuous_const.mul (c1 0))).mul (c2 0)

lemma pay_cont : Continuous (fun p : OptMixed 2 × LearnMixed 2 => game.pay p.1.1 p.2.1) := by
  simp only [pay_eq]
  exact (c1 0).mul ((c2 0).add (c2 1))

lemma br_pt (a : Fin 2) : (pt a a).2.1 ∈ game.BR (pt a a).1.1 := by
  rw [mem_BR]
  refine ⟨(pt a a).2.2, fun y' hy' => ?_⟩
  rw [mem_simplex2] at hy'
  fin_cases a <;> simp [pt] <;> linarith [hy'.1, hy'.2.1, hy'.2.2]

lemma nu_feasible : nu ∈ game.BSEFeasible (1/4) := by
  refine ⟨nu_prob, nu_integrable _ util_cont, nu_integrable _ pay_cont, ?_, ?_⟩
  · rw [nu_int _ pay_cont]
    simp [pay_eq, pt]
  · intro p hp
    rcases nu_support p hp with rfl | rfl
    · exact br_pt 0
    · exact br_pt 1

lemma bse_ge : ((5/2 : ℝ) : EReal) ≤ game.BSE (1/4) := by
  unfold BudgetedGame.BSE
  refine le_iSup₂_of_le nu nu_feasible ?_
  rw [nu_int _ util_cont]
  simp [util_eq, pt]
  norm_cast
  norm_num

end Dev.Supp

theorem chk_bse_strictly_exceeds_single_pair :
    ∃ (nO nL : ℕ) (G : BudgetedGame nO nL) (ρ : ℝ), G.SE ρ < G.BSE ρ := by
  refine ⟨2, 2, Dev.Supp.game, 1/4, ?_⟩
  refine lt_of_le_of_lt (Dev.Supp.se_le _ rfl) (lt_of_lt_of_le ?_ Dev.Supp.bse_ge)
  exact_mod_cast (by norm_num : (0:ℝ) < 5/2)
end BudgetedAuctionLearning.Robustness.Supplement
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.Supplement.chk_bse_strictly_exceeds_single_pair := @BudgetedAuctionLearning.Robustness.Supplement.chk_bse_strictly_exceeds_single_pair

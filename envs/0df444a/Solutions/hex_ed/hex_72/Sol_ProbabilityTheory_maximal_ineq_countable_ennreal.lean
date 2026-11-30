-- Prove2me | solution 1 for ProbabilityTheory.maximal_ineq_countable_ennreal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:06:59.782249+00:00
-- url     : https://prove2.me/submissions/1aa90a67-df7c-4e29-be8d-1ac9973c432c

import Theorems.hex_6f.hex_cc.Thm_IsCadlag_comp_of_monotone_of_continuous
import Theorems.hex_bd.hex_b7.Thm_IsCadlag_finite_largeLeftJumpSet
import Theorems.hex_18.hex_a4.Thm_IsCadlag_leftJumpSet_eq_discontinuitySet
import Theorems.hex_35.hex_7c.Thm_IsCadlag_norm
import Theorems.hex_cd.hex_c6.Thm_IsCadlag_norm_sq
import Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
import Theorems.hex_f5.hex_81.Thm_IsRightContinuous_comp_of_monotone_of_continuous
import Theorems.hex_7a.hex_96.Thm_MeasureTheory_Martingale_indexComap
import Theorems.hex_9e.hex_83.Thm_MeasureTheory_Martingale_indicator
import Theorems.hex_49.hex_60.Thm_MeasureTheory_Martingale_stronglyMeasurable_u0027__p2m_772617131d2e
import Theorems.hex_ea.hex_da.Thm_MeasureTheory_Martingale_submartingale_convex_comp
import Theorems.hex_2b.hex_ce.Thm_MeasureTheory_Martingale_submartingale_norm
import Theorems.hex_e2.hex_df.Thm_MeasureTheory_Submartingale_indexComap
import Theorems.hex_5d.hex_20.Thm_MeasureTheory_Submartingale_monotone_convex_comp
import Theorems.hex_17.hex_df.Thm_ProbabilityTheory_maximal_ineq_finset
import Theorems.hex_2d.hex_ac.Thm_tendsto_inv_add_atTop_nhds_zero_nat
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

/-! # Doob's Lᵖ inequality

-/


open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]



-- TODO: Mathlib version uses `ε • (P ...) ≤ ENNReal.ofReal (∫ ω in ..., ... ∂P)`
-- which should be changed to `ε • (P.real ...) ≤ ∫ ω in ..., ... ∂P`,
-- using the more recent `Measure.real` API as follows:

-- NB: This might be shortended, if the mathlib result is generalized to
-- a more general discrete index space.

variable [Countable ι]

theorem solution (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0)
    (n : ι) :
    ε • P.real {ω | (ε : ℝ≥0∞) ≤ ⨆ i ≤ n, ENNReal.ofReal (Y i ω)} ≤
      ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ i ≤ n, ENNReal.ofReal (Y i ω)}, Y n ω ∂P := by
  let supY (ω : Ω) := ⨆ i ≤ n, ENNReal.ofReal (Y i ω)
  -- WLOG `ε > 0`
  rcases eq_or_ne ε 0 with rfl | hε0
  · simpa using integral_nonneg (hnonneg n)
  -- Construct an increasing sequence `J k` of finite sets with union `(-∞, n]`
  have : Nonempty ι := ⟨n⟩
  obtain ⟨f : ℕ → ι, hf⟩ := exists_surjective_nat ι
  let J (k : ℕ) : Finset ι := insert n ((range k).image f |>.filter (· ≤ n))
  have hJn (k) : ∀ i ∈ J k, i ≤ n := by simp [J]
  have hnJ (k) : n ∈ J k := by simp [J]
  have hJne (k) : (J k).Nonempty := Finset.insert_nonempty ..
  have hJmono {k l : ℕ} (hkl : k ≤ l) : J k ⊆ J l := by unfold J; gcongr
  have hmemJ (k) (h : f k ≤ n) : f k ∈ J (k + 1) := by
    simpa [J, h] using .inr ⟨k, by omega, rfl⟩
  -- The long inequality (see blueprint)
  have hlt (ε' : ℝ≥0) (hε' : ε' < ε) :
    ε' • P.real {ω | (ε' : ℝ≥0∞) < supY ω} ≤ ∫ ω in {ω | (ε' : ℝ≥0∞) ≤ supY ω}, Y n ω ∂P := by
    have hbdd : BddAbove <| Set.range fun k ↦
        ∫ ω in {ω | (ε' : ℝ) ≤ (J k).sup' (hJne k) fun i ↦ Y i ω}, Y n ω ∂P := by
      use ∫ ω, Y n ω ∂P
      simpa [upperBounds] using fun k ↦
        setIntegral_le_integral (hsub.integrable n) (.of_forall (hnonneg n))
    calc
      _ = ε' • P.real (⋃ i ≤ n, {ω | (ε' : ℝ) < Y i ω}) := by
        congr 2
        ext ω
        simp_rw [supY, lt_iSup_iff]
        lift Y to ι → Ω → ℝ≥0 using hnonneg
        simp
      _ = ε' • P.real (⋃ k, {ω | (ε' : ℝ) < (J k).sup' (hJne k) fun i ↦ Y i ω}) := by
        congr!
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, lt_sup'_iff]
        constructor
        · rintro ⟨i, hi, h⟩
          obtain ⟨k, rfl⟩ := hf i
          use k + 1, f k, hmemJ k hi
        · rintro ⟨k, i, hi, h⟩
          use i, by simp [hJn k i hi]
      _ = ⨆ k, ε' • P.real {ω | (ε' : ℝ) < (J k).sup' (hJne k) fun i ↦ Y i ω} := by
        rw [Measure.real, Monotone.measure_iUnion, ENNReal.toReal_iSup]
        · apply Real.mul_iSup_of_nonneg
          simp
        · finiteness
        intro k l hkl
        simpa using fun ω i hi h ↦ ⟨i, hJmono hkl hi, h⟩
      _ ≤ ⨆ k, ε' • P.real {ω | (ε' : ℝ) ≤ (J k).sup' (hJne k) fun i ↦ Y i ω} := by
        gcongr
        · use ε' • P.real Set.univ
          simp only [upperBounds, le_sup'_iff, Set.mem_range, forall_exists_index,
            forall_apply_eq_imp_iff, Set.mem_ofPred_eq]
          intro k
          gcongr
          · finiteness -- gcongr bug?
          simp
        · finiteness -- gcongr bug?
        · exact fun h ↦ h.le
      _ ≤ ⨆ k, ∫ ω in {ω | (ε' : ℝ) ≤ (J k).sup' (hJne k) fun i ↦ Y i ω}, Y n ω ∂P := by
        gcongr with k
        exact maximal_ineq_finset hsub hnonneg ε' (hJn k) (hnJ k)
      _ ≤ ∫ ω in {ω | (ε' : ℝ≥0∞) ≤ supY ω}, Y n ω ∂P := by
        refine (ciSup_le_iff hbdd).mpr fun k ↦ ?_
        gcongr with ω
        · filter_upwards; exact fun ω ↦ hnonneg _ _
        · exact (hsub.integrable n).restrict
        · simp only [le_sup'_iff, forall_exists_index, and_imp]
          intro i hi h
          apply le_iSup₂_of_le i (hJn k i hi)
          lift Y to ι → Ω → ℝ≥0 using hnonneg
          simpa using h
  -- Take `ε' := ε - 1 / (r + 1) ↑ ε` where `r → ∞`
  -- (This is needed instead of `ε' ↑ ε` directly, because `tendsto_measure_iInter_atTop` and
  -- `tendsto_setIntegral_of_antitone` lemmas require `atTop` instead of `𝓝[<] ε`)
  clear * - hε0 hsub hlt
  let ε' (r : ℕ) : ℝ≥0 := ε - (r + 1 : ℝ≥0)⁻¹
  -- TODO: is there a way to avoid duplicaiton below
  have hinter_lt (c : Ω → ℝ≥0∞) : {ω | ε ≤ c ω} = ⋂ r : ℕ, {ω | ε' r < c ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h r
      push_cast [ε']
      exact h.trans_lt' (ENNReal.sub_lt_self (by simp) (by simpa) (by simp))
    · refine fun h ↦ le_of_forall_lt fun ε' hε' ↦ ?_
      have : Tendsto (fun r : ℕ ↦ (((r + 1)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
        rw [← ENNReal.tendsto_toNNReal_iff (by finiteness) (by finiteness)]
        change Tendsto (fun r : ℕ ↦ _) _ _
        simp only [ne_eq, add_eq_zero, Nat.cast_eq_zero, one_ne_zero, and_false,
          not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one,
          comp_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_zero]
        exact tendsto_inv_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      obtain ⟨r, hr⟩ := this.eventually_lt_const (tsub_pos_of_lt hε') |>.exists
      exact (lt_tsub_comm.mp hr).trans (h r)
  have hinter_le (c : Ω → ℝ≥0∞) : {ω | ε ≤ c ω} = ⋂ r : ℕ, {ω | ε' r ≤ c ω} := by
    -- same as hinter, but with ≤ instead of <
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h r
      push_cast [ε']
      exact h.trans' tsub_le_self
    · refine fun h ↦ le_of_forall_lt fun ε' hε' ↦ ?_
      have : Tendsto (fun r : ℕ ↦ (((r + 1)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
        rw [← ENNReal.tendsto_toNNReal_iff (by finiteness) (by finiteness)]
        change Tendsto (fun r : ℕ ↦ _) _ _
        simp only [ne_eq, add_eq_zero, Nat.cast_eq_zero, one_ne_zero, and_false,
          not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one,
          comp_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_zero]
        exact tendsto_inv_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      obtain ⟨r, hr⟩ := this.eventually_lt_const (tsub_pos_of_lt hε') |>.exists
      exact (lt_tsub_comm.mp hr).trans_le (h r)
  have hmeasY (i : ι) : Measurable (Y i) :=
    (hsub.stronglyMeasurable i).measurable.mono (𝓕.le _) (le_refl _)
  have hε'mono : Monotone fun r ↦ (ε' r : ℝ≥0∞) := by intro _ _ _; dsimp [ε']; gcongr
  -- LHS of `hlt` tends to LHS of `⊢`
  have hl : Tendsto
      (fun r : ℕ ↦ ε' r • P.real {ω | ε' r < supY ω})
      atTop (𝓝 <| ε • P.real {ω | ε ≤ supY ω}) := by
    apply (show Tendsto .. by simpa using tendsto_inv_add_atTop_nhds_zero_nat.const_sub ε).smul
    erw [ENNReal.tendsto_toReal_iff (by finiteness) (by finiteness)]
    convert tendsto_measure_iInter_atTop ?_ ?_ ?_
    · rfl
    · exact hinter_lt supY
    · infer_instance
    · exact fun r ↦ (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet
    · exact Set.monotone_preimage.comp_antitone hε'mono.Ioi
    · use 0; finiteness
  -- RHS of `hlt` tends to RHS of `⊢`
  have hr : Tendsto
      (fun r : ℕ ↦ ∫ ω in {ω | ε' r ≤ supY ω}, Y n ω ∂P)
      atTop (𝓝 <| ∫ ω in {ω | ε ≤ supY ω}, Y n ω ∂P) := by
    convert tendsto_setIntegral_of_antitone ?_ ?_ ?_
    · exact hinter_le supY
    · infer_instance
    · exact fun r ↦ measurableSet_le measurable_const (by fun_prop)
    · exact Set.monotone_preimage.comp_antitone hε'mono.Ici
    · use 0; exact (hsub.integrable n).integrableOn
  -- Conclude
  exact le_of_tendsto_of_tendsto hl hr (.of_forall fun r ↦ hlt _ (by simpa [ε'] using hε0.bot_lt))
-- TODO: add this to Mathlib

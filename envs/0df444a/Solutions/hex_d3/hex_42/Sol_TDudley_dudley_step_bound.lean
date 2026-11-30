-- Prove2me | solution 1 for TDudley.dudley_step_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:40.215432+00:00
-- url     : https://prove2.me/submissions/6a53d978-618c-4031-aa62-3d804caa0640

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_b0.hex_04.Thm_TDudley_expectation_bound_chain_step

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {T : Set α}
  {X : Ω → α → ℝ}
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) μ)
  (U_curr U_next : Set α)
  (hU_curr_subset : U_curr ⊆ T)
  (hU_next_subset : U_next ⊆ T)
  (hU_next_finite : U_next.Finite)
  (pi_map : α → α)
  (h_pi : ∀ u ∈ U_next, pi_map u ∈ U_curr)
  (eps : ℝ) (heps : 0 ≤ eps)
  (h_dist : ∀ u ∈ U_next, dist u (pi_map u) ≤ eps)
  (h_card : U_next.ncard ≤ subsetENetCard T (eps / 2))
  (h_consistent : subsetENetCard T (eps / 2) = 1 → ∀ u ∈ U_next, u = pi_map u)
  :
  ∫ ω, (⨆ u ∈ U_next, |X ω u - X ω (pi_map u)|) ∂μ ≤ 4 * eps * Real.sqrt (Real.log (subsetENetCard T (eps / 2))) := by
    
    have h_exp_bound : ∫ ω, (⨆ u ∈ U_next, |X ω u - X ω (pi_map u)|) ∂μ ≤
      eps * Real.sqrt (2 * Real.log (U_next.ncard)) + eps * Real.sqrt (2 * Real.log 2) := by
        apply_rules [ expectation_bound_chain_step ];
    by_cases h_card_ge_two : 2 ≤ subsetENetCard T (eps / 2);
    · 
      have h_log_ineq : Real.sqrt (2 * Real.log (U_next.ncard)) + Real.sqrt (2 * Real.log 2) ≤ 4 * Real.sqrt (Real.log (subsetENetCard T (eps / 2))) := by
        have h_log_ineq : Real.sqrt (2 * Real.log (U_next.ncard)) ≤ Real.sqrt (2 * Real.log (subsetENetCard T (eps / 2))) := by
          by_cases hU_next_empty : U_next.ncard = 0;
          · simp [hU_next_empty];
          · exact Real.sqrt_le_sqrt <| mul_le_mul_of_nonneg_left ( Real.log_le_log ( Nat.cast_pos.mpr <| Nat.pos_of_ne_zero hU_next_empty ) <| Nat.cast_le.mpr h_card ) zero_le_two;
        have h_log_ineq : Real.sqrt (2 * Real.log 2) ≤ 2 * Real.sqrt (Real.log (subsetENetCard T (eps / 2))) := by
          rw [ Real.sqrt_le_iff ];
          exact ⟨ by positivity, by rw [ mul_pow, Real.sq_sqrt ( Real.log_nonneg ( mod_cast h_card_ge_two.trans' ( by norm_num ) ) ) ] ; nlinarith [ Real.log_pos one_lt_two, Real.log_le_log ( by positivity ) ( show ( subsetENetCard T ( eps / 2 ) : ℝ ) ≥ 2 by norm_cast ) ] ⟩;
        linarith [ show Real.sqrt ( 2 * Real.log ( subsetENetCard T ( eps / 2 ) ) ) ≤ 2 * Real.sqrt ( Real.log ( subsetENetCard T ( eps / 2 ) ) ) by rw [ Real.sqrt_mul ( by positivity ) ] ; nlinarith [ Real.sqrt_nonneg 2, Real.sqrt_nonneg ( Real.log ( subsetENetCard T ( eps / 2 ) ) ), Real.mul_self_sqrt ( show 0 ≤ 2 by positivity ), Real.mul_self_sqrt ( show 0 ≤ Real.log ( subsetENetCard T ( eps / 2 ) ) by exact Real.log_nonneg ( by norm_cast; linarith ) ) ] ];
      nlinarith;
    · interval_cases _ : subsetENetCard T ( eps / 2 ) <;> simp +decide at h_card ⊢;
      · simp_all +decide [ Set.ncard_def ];
      · rw [ MeasureTheory.integral_eq_zero_of_ae ];
        filter_upwards [ ] with;
        by_cases hU_nonempty : U_next.Nonempty
        · haveI : Nonempty α := ⟨hU_nonempty.some⟩
          refine' le_antisymm _ _;
          · apply ciSup_le
            intro u
            rw [ ciSup_eq_ite ]
            split_ifs with hu <;> norm_num
            rw [ ← h_consistent rfl u hu, sub_self ]
          · exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
        · rw [Set.not_nonempty_iff_eq_empty.mp hU_nonempty]
          simp
end TDudley

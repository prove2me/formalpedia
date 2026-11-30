-- Prove2me | solution 1 for TDudley.dudley_step_bound_tight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:45.680926+00:00
-- url     : https://prove2.me/submissions/4653c028-2d3a-48a6-82db-25d6d7f3cac3

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_22.hex_11.Thm_TDudley_sub_gaussian_max_abs_bound
import Theorems.hex_4b.hex_cb.Thm_TDudley_IsSubGaussian_mono
import Theorems.hex_6c.hex_51.Thm_TDudley_log_inequality_for_dudley
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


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
  ∫ ω, (⨆ u ∈ U_next, |X ω u - X ω (pi_map u)|) ∂μ ≤ 2 * eps * Real.sqrt (Real.log (subsetENetCard T (eps / 2))) := by
    by_cases h_cases : subsetENetCard T (eps / 2) = 1;
    · norm_num [ h_cases ];
      refine' MeasureTheory.integral_nonpos fun ω => _;
      by_cases hU_nonempty : U_next.Nonempty
      · haveI : Nonempty α := ⟨hU_nonempty.some⟩
        apply ciSup_le
        intro u
        rw [ciSup_eq_ite]
        split_ifs with hu
        · have h_eq : u = pi_map u := h_consistent h_cases u hu
          have hXu : X ω u = X ω (pi_map u) := congrArg (fun z => X ω z) h_eq
          have h_zero : X ω u - X ω (pi_map u) = 0 := by linarith
          simp [h_zero]
        · norm_num
      · rw [Set.not_nonempty_iff_eq_empty.mp hU_nonempty]
        simp
    · 
      set N := subsetENetCard T (eps / 2);
      
      have h_sub_gaussian_max_abs_bound : ∫ ω, ⨆ u ∈ U_next, |X ω u - X ω (pi_map u)| ∂μ ≤ eps * Real.sqrt (2 * Real.log (2 * U_next.ncard)) := by
        have h_sub_gaussian_max_abs_bound : ∀ u ∈ U_next, IsSubGaussian (fun ω => X ω u - X ω (pi_map u)) (eps ^ 2) μ := by
          intro u hu; specialize h_sg u ( hU_next_subset hu ) ( pi_map u ) ( hU_curr_subset ( h_pi u hu ) ) ; exact (by
          exact IsSubGaussian_mono h_sg ( pow_le_pow_left₀ ( dist_nonneg ) ( h_dist u hu ) 2 ));
        by_cases h : U_next.Nonempty;
        · convert sub_gaussian_max_abs_bound ( show 0 ≤ eps ^ 2 by positivity ) ( show ∀ i : U_next, IsSubGaussian ( fun ω => X ω i - X ω ( pi_map i ) ) ( eps ^ 2 ) μ from fun i => h_sub_gaussian_max_abs_bound i i.2 ) using 1;
          any_goals exact Set.Finite.fintype hU_next_finite;
          · congr! 2;
            convert ( ciSup_eq_of_forall_le_of_forall_lt_exists_gt _ _ );
            · exact ⟨ h.some ⟩;
            · intro i;
              rw [ @ciSup_eq_ite ];
              split_ifs <;> norm_num;
              · apply le_csSup;
                · exact Set.Finite.bddAbove ( Set.Finite.subset ( hU_next_finite.image fun u => |X ‹_› u - X ‹_› ( pi_map u )| ) fun x hx => by
                    rcases hx with ⟨u, rfl⟩
                    exact ⟨u, u.2, rfl⟩ );
                · exact ⟨ ⟨ i, by assumption ⟩, rfl ⟩;
              · exact Real.iSup_nonneg fun _ => abs_nonneg _;
            · intro w hw;
              contrapose! hw;
              convert ciSup_le _;
              · exact ⟨ h.some, h.choose_spec ⟩;
              · exact fun x => le_trans ( by simp +decide [ x.2 ] ) ( hw x );
          · simp +decide [ mul_assoc, mul_comm, Real.sqrt_mul, heps ]
          · exact ⟨ h.some, h.choose_spec ⟩;
        · rw [ show U_next = ∅ by simp [ Set.not_nonempty_iff_eq_empty.mp h ] ] ; norm_num;
      
      have h_log_inequality : Real.sqrt (2 * Real.log (2 * U_next.ncard)) ≤ 2 * Real.sqrt (Real.log N) := by
        have h_log_inequality : Real.sqrt (2 * Real.log (2 * N)) ≤ 2 * Real.sqrt (Real.log N) := by
          by_cases hN : N = 0;
          · simp [hN];
          · have h_log_inequality : Real.sqrt (2 * Real.log (2 * N)) ≤ 2 * Real.sqrt (Real.log N) := by
              have hN_ge_2 : 2 ≤ N := by
                exact Nat.lt_of_le_of_ne ( Nat.pos_of_ne_zero hN ) ( Ne.symm h_cases )
              exact log_inequality_for_dudley N hN_ge_2;
            exact h_log_inequality;
        refine' le_trans _ h_log_inequality;
        by_cases h : U_next.ncard = 0
        · simp [h]
        · have hU_next_ncard_pos : 0 < U_next.ncard := Nat.pos_of_ne_zero h
          have hlog_le : Real.log (2 * U_next.ncard) ≤ Real.log (2 * N) := by
            apply Real.log_le_log
            · norm_cast
              exact Nat.mul_pos zero_lt_two hU_next_ncard_pos
            · norm_cast
              nlinarith
          have hmul_le : 2 * Real.log (2 * U_next.ncard) ≤ 2 * Real.log (2 * N) := by
            nlinarith
          exact Real.sqrt_le_sqrt hmul_le
      nlinarith
end TDudley

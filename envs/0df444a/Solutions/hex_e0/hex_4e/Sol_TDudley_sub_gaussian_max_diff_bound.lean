-- Prove2me | solution 1 for TDudley.sub_gaussian_max_diff_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:39.947887+00:00
-- url     : https://prove2.me/submissions/bfacc0b4-753e-41d2-a233-9052c1aa4e6b

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_2f.hex_66.Thm_TDudley_metric_entropy_bound_for_sub_gaussian_maxima_fintype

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
  {α : Type*} [MeasurableSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → α → ℝ}
  {U : Set α} (hU_fin : U.Finite) (hU_nonempty : U.Nonempty)
  {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  (h_sg : ∀ u ∈ U, ∀ v ∈ U, IsSubGaussian (fun ω => X ω u - X ω v) σ_sq μ) :
  ∫ ω, (⨆ u ∈ U, ⨆ v ∈ U, X ω u - X ω v) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (U.ncard ^ 2)) := by
    
    set ι := {p : α × α | p.1 ∈ U ∧ p.2 ∈ U};
    
    have h_metric_entropy : ∫ ω, (⨆ p : ι, (X ω p.val.1) - (X ω p.val.2)) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (ι.ncard)) := by
      have h_card : ∫ ω, (⨆ p : ι, (X ω p.val.1 - X ω p.val.2)) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (Nat.card ι)) := by
        have h_finite : Finite ι := by
          exact Set.Finite.to_subtype ( hU_fin.prod hU_fin )
        have h_nonempty : Nonempty ι := by
          exact ⟨ ⟨ hU_nonempty.some, hU_nonempty.some ⟩, hU_nonempty.choose_spec, hU_nonempty.choose_spec ⟩
        convert metric_entropy_bound_for_sub_gaussian_maxima_fintype _ _;
        all_goals try assumption;
        convert Nat.card_eq_fintype_card;
        · exact Set.Finite.fintype ( Set.finite_coe_iff.mp h_finite );
        · exact fun i => h_sg _ i.2.1 _ i.2.2;
      simpa [Nat.card_coe_set_eq] using h_card
    convert h_metric_entropy using 3;
    · convert ( ciSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ );
      · exact ⟨ hU_nonempty.some ⟩;
      · intro i;
        by_cases hi : i ∈ U <;> simp +decide [ hi ];
        · convert ciSup_le _;
          · exact ⟨ i ⟩;
          · intro x;
            rw [ @ciSup_eq_ite ];
            split_ifs <;> [ exact le_ciSup ( show BddAbove ( Set.range fun p : { p : α × α // p.1 ∈ U ∧ p.2 ∈ U } => X _ p.val.1 - X _ p.val.2 ) from by
                                              exact Set.Finite.bddAbove ( Set.Finite.subset ( hU_fin.prod hU_fin |> Set.Finite.image fun p : α × α => X ‹_› p.1 - X ‹_› p.2 ) fun p hp => by
                                                rcases hp with ⟨q, rfl⟩
                                                exact ⟨q.1, ⟨q.2.1, q.2.2⟩, rfl⟩ ) ) ⟨ ( i, x ), hi, by assumption ⟩ ; exact le_trans ( by norm_num ) ( Real.sSup_nonneg _ fun p hp => by unreachable! ) ];
            refine' le_trans _ ( le_ciSup _ ⟨ ( i, i ), hi, hi ⟩ ) ; norm_num;
            exact Set.Finite.bddAbove ( Set.Finite.subset ( Set.Finite.image ( fun p : α × α => X ‹_› p.1 - X ‹_› p.2 ) ( hU_fin.prod hU_fin ) ) fun p hp => by
              rcases hp with ⟨q, rfl⟩
              exact ⟨q, ⟨q.2.1, q.2.2⟩, rfl⟩ );
        · refine' le_trans _ ( le_ciSup _ ⟨ ( hU_nonempty.some, hU_nonempty.some ), hU_nonempty.choose_spec, hU_nonempty.choose_spec ⟩ ) ; norm_num;
          exact Set.Finite.bddAbove ( Set.Finite.subset ( hU_fin.prod hU_fin |> Set.Finite.image fun p : α × α => X ‹_› p.1 - X ‹_› p.2 ) fun x hx => by
            rcases hx with ⟨q, rfl⟩
            exact ⟨q, ⟨q.2.1, q.2.2⟩, rfl⟩ );
      · intro w hw
        obtain ⟨p, hp⟩ : ∃ p : ι, w < X ‹_› p.val.1 - X ‹_› p.val.2 := by
          contrapose! hw;
          convert ciSup_le _;
          · exact ⟨ ⟨ ⟨ hU_nonempty.some, hU_nonempty.some ⟩, hU_nonempty.choose_spec, hU_nonempty.choose_spec ⟩ ⟩;
          · exact hw;
        use p.val.1;
        rw [ ciSup_pos ];
        · refine' lt_of_lt_of_le hp ( le_trans _ ( le_ciSup _ p.val.2 ) );
          · exact le_ciSup ⟨X ‹_› p.val.1 - X ‹_› p.val.2, Set.forall_mem_range.2 fun _ => le_rfl⟩ p.2.2
          · refine' ⟨ ∑ v ∈ hU_fin.toFinset, |X ‹_› p.val.1 - X ‹_› v|, Set.forall_mem_range.2 fun v => _ ⟩;
            rw [ @ciSup_eq_ite ];
            split_ifs <;> [ exact le_trans ( le_abs_self _ ) ( Finset.single_le_sum ( fun a _ => abs_nonneg ( X ‹_› p.val.1 - X ‹_› a ) ) ( hU_fin.mem_toFinset.mpr ‹_› ) ) ; exact le_trans ( by norm_num ) ( Finset.sum_nonneg fun a _ => abs_nonneg _ ) ];
        · exact p.2.1;
    · rw [ show ι = U ×ˢ U by ext x; simp [ι, Set.mem_prod], Set.ncard_prod ] ; simp +decide [ sq ]
end TDudley

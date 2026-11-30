-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.Dw_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:41:07.012191+00:00
-- url     : https://prove2.me/submissions/7ea72acc-3081-44ee-a001-6d1b589d40ed

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Theorems.hex_d8.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_Dw_tsupport
import Theorems.hex_c0.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_Dw_joint
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution {Φ : Mat k r → ℂ} (hΦ : ContDiff ℝ ninf Φ) (hc : HasCompactSupport Φ) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : Fin j → Mat k r, (∀ i a b, ‖q i a b‖ ≤ 1) → ∀ x, ‖Dw (List.ofFn q) Φ x‖ ≤ M := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin j → Mat k r) 1).prod hc).exists_bound_of_continuousOn
    (Dw_joint hΦ j).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun q hq x => ?_⟩
  by_cases hx : x ∈ tsupport Φ
  · have hq' : q ∈ Metric.closedBall (0 : Fin j → Mat k r) 1 := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      exact (Matrix.norm_le_iff zero_le_one).2 (hq i)
    exact (hC (q, x) ⟨hq', hx⟩).trans (le_max_left _ _)
  · have : Dw (List.ofFn q) Φ x = 0 := by
      by_contra hne
      exact hx (Dw_tsupport Φ _ (subset_tsupport _ hne))
    rw [this, norm_zero]
    exact le_max_right _ _
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA

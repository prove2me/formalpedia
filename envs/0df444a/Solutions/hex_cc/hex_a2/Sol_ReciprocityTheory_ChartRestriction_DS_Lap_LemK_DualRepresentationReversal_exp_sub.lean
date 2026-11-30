-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal.exp_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:34:16.673447+00:00
-- url     : https://prove2.me/submissions/7e96bdd1-73f9-40c9-8184-58f278f76fd1

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_6d.hex_c3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoA
import Definitions.hex_9e.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_OfDInjective
import Theorems.hex_be.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_Pr_conj
import Theorems.hex_21.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_Pr_Pr
import Theorems.hex_1d.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_Pr_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix ComplexConjugate
open ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal
theorem _root_.solution (A : Matrix (Fin n) (Fin n) ℂ) : NormedSpace.exp (sub A) = sub (NormedSpace.exp A) := by
  have hu : IsUnit (Pr n) := ⟨⟨Pr n, Pr n, Pr_Pr, Pr_Pr⟩, rfl⟩
  rw [← Pr_conj, ← Pr_conj (NormedSpace.exp A)]
  have h1 : Pr n * A * Pr n = Pr n * A * (Pr n)⁻¹ := by rw [Pr_inv]
  rw [h1, Matrix.exp_conj _ _ hu, Pr_inv]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal

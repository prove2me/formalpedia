-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.aeval_mem_invariant_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:50:51.203807+00:00
-- url     : https://prove2.me/submissions/67560b76-37c4-4fb5-ad15-ce8273cf24e9

import Theorems.hex_9b.hex_5a.Thm_P2M_UpperTheory_Reformulated_B_Qj11_aeval_mem_invariant_submodule__dd34f4fa0fb7
import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_60.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalMemInvariantSubmodule
import Definitions.hex_71.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_GeneratedSubmoduleStableUnderAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (A : Module.End ℂ Y) (p : Submodule ℂ Y) (hA : ∀ y ∈ p, A y ∈ p)
    (q : ℂ[X]) : ∀ y ∈ p, aeval A q y ∈ p := by
  first | exact _root_.P2M_UpperTheory_Reformulated_B_Qj11_aeval_mem_invariant_submodule__dd34f4fa0fb7 .. | (apply _root_.P2M_UpperTheory_Reformulated_B_Qj11_aeval_mem_invariant_submodule__dd34f4fa0fb7 <;> assumption) | (intros; apply _root_.P2M_UpperTheory_Reformulated_B_Qj11_aeval_mem_invariant_submodule__dd34f4fa0fb7 <;> assumption) | (apply @_root_.P2M_UpperTheory_Reformulated_B_Qj11_aeval_mem_invariant_submodule__dd34f4fa0fb7 <;> assumption) | (intros; apply @_root_.P2M_UpperTheory_Reformulated_B_Qj11_aeval_mem_invariant_submodule__dd34f4fa0fb7 <;> assumption) | (apply @_root_.P2M_UpperTheory_Reformulated_B_Qj11_aeval_mem_invariant_submodule__dd34f4fa0fb7 <;> first | assumption | infer_instance)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK

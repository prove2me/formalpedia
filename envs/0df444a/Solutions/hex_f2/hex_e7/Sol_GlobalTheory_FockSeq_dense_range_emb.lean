-- Prove2me | solution 1 for GlobalTheory.FockSeq.dense_range_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:27.167808+00:00
-- url     : https://prove2.me/submissions/f7be2356-07a1-475d-99d9-90b2fbfbadfb

import Mathlib
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Theorems.hex_0a.hex_2e.Thm_GlobalTheory_FockSeq_wt_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockSeq
open MvPolynomial GlobalTheory.FockAlg
variable {σ : Type}
variable [DecidableEq σ]
namespace GlobalTheory.FockSeq
theorem _root_.solution : Dense (Set.range (emb σ)) := by
  intro x
  have hx := lp.hasSum_single (E := fun _ : σ →₀ ℕ => ℂ) (p := 2) ENNReal.ofNat_ne_top x
  rw [HasSum] at hx
  refine mem_closure_of_tendsto hx (Filter.Eventually.of_forall fun s => ?_)
  refine ⟨∑ α ∈ s, monomial α (x α / wt α), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [emb_monomial, div_mul_cancel₀ _ (wt_ne_zero α)]
end GlobalTheory.FockSeq

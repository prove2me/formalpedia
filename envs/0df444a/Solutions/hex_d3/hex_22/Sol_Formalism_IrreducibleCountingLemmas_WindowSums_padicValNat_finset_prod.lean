-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.padicValNat_finset_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:50:16.312783+00:00
-- url     : https://prove2.me/submissions/6d06d113-c9a5-4f92-8813-39d7d20e65ff

import Definitions.hex_dc.hex_65.Def_Formalism_PadicSubsetSums_CentralIdempotents_WindowSums
import Definitions.hex_d9.hex_cd.Def_Formalism_PadicSubsetSums_StableGradedCounts_PadicValCardGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
namespace Formalism.IrreducibleCountingLemmas.WindowSums
theorem _root_.solution {ι : Type} (p : ℕ) [Fact p.Prime] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, f i ≠ 0) : padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a t ha ih h
  have hrest : ∀ i ∈ t, f i ≠ 0 := fun i hi => h i (Finset.mem_insert_of_mem hi)
  rw [Finset.prod_insert ha, Finset.sum_insert ha,
    padicValNat.mul (h a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.mpr hrest),
    ih hrest]
end Formalism.IrreducibleCountingLemmas.WindowSums

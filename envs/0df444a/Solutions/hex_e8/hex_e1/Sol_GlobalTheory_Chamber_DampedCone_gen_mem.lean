-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.gen_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:41:04.530431+00:00
-- url     : https://prove2.me/submissions/c9f86ce3-9840-498e-8128-63bbf1c92594

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_6d.hex_12.Thm_GlobalTheory_Chamber_DampedCone_wt_mem
import Theorems.hex_57.hex_22.Thm_GlobalTheory_Chamber_DampedCone_wt_orth
import Theorems.hex_36.hex_39.Thm_GlobalTheory_Chamber_DampedCone_rt_mem
import Theorems.hex_8f.hex_8f.Thm_GlobalTheory_Chamber_DampedCone_subset_erase
import Theorems.hex_87.hex_6c.Thm_GlobalTheory_Chamber_DampedCone_orth_mono
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution (hSP : S ⊆ P) (hRS : R ⊆ S) : ∀ i, gen P S R i ∈ aMQ (aP P) R := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · exact ⟨wt_mem hSP (mem_sdiff.1 hu).1, orth_mono hRS (wt_orth _ _)⟩
  · exact ⟨vecSpan_mono hSP (rt_mem (mem_sdiff.1 hu).1), orth_mono (subset_erase hRS hu) (wt_orth _ _)⟩
end GlobalTheory.Chamber.DampedCone

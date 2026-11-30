-- Prove2me | solution 1 for GlobalTheory.SeqCx.OneTermEnd.slicePr_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:35.007407+00:00
-- url     : https://prove2.me/submissions/31242fca-757a-4c50-ae56-69345056803e

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_d7.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsBdOfVbdEqOfOneTermCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.SeqCx.OneTermEnd
open GlobalTheory.SeqCx
open Classical
private theorem slicePr_apply_eq (V W : Type) (w : List W) (z : List V × List W →₀ ℤ)
    (l : List V) : slicePr V W w z l = z (l, w) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single q c =>
    obtain ⟨l', w'⟩ := q
    simp only [slicePr, Finsupp.linearCombination_single]
    by_cases h : w' = w
    · subst h
      simp [Finsupp.single_apply]
    · simp [h, Finsupp.single_apply, Ne.symm h]
end GlobalTheory.SeqCx.OneTermEnd
section
open GlobalTheory.SeqCx
end
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.OneTermEnd
open GlobalTheory.SeqCx
open Classical
namespace GlobalTheory.SeqCx.OneTermEnd
theorem _root_.solution {V W : Type} (D : Set (List V × List W)) (p b : ℕ) (w : List W) :
    ∀ z ∈ chains2 D p b, slicePr V W w z ∈ chains {l | (l, w) ∈ D} p := by
  intro z hz
  rw [chains, Finsupp.mem_supported]
  intro l hl
  rw [Finset.mem_coe, Finsupp.mem_support_iff, slicePr_apply_eq] at hl
  have h := (Finsupp.mem_supported ℤ z).mp hz (Finsupp.mem_support_iff.mpr hl)
  exact ⟨h.1, h.2.1⟩
end GlobalTheory.SeqCx.OneTermEnd

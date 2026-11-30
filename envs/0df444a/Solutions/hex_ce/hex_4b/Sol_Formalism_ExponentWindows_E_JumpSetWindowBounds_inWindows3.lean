-- Prove2me | solution 1 for Formalism.ExponentWindows.E.JumpSetWindowBounds.inWindows3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:47:19.646257+00:00
-- url     : https://prove2.me/submissions/81c6c883-f718-4e32-bcca-1af571f06c6f

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
namespace Formalism.ExponentWindows.E.JumpSetWindowBounds
theorem _root_.solution {JS : Finset ℤ} {a0 a1 a2 : ℤ} {y0 y1 y2 R : ℕ}
    (h : ∀ i ∈ JS, ((a0 ≤ i ∧ i < a0 + (y0 : ℤ)) ∨ (a1 ≤ i ∧ i < a1 + (y1 : ℤ)) ∨
      (a2 ≤ i ∧ i < a2 + (y2 : ℤ))) ∧ |i| ≤ (R : ℤ)) :
    InWindows JS 3 ![a0, a1, a2] ![y0, y1, y2] R := by
  refine ⟨fun i hi => ?_, fun i hi => (h i hi).2⟩
  rw [Finset.mem_biUnion]
  rcases (h i hi).1 with h0 | h1 | h2
  · exact ⟨0, Finset.mem_univ _, by simpa [Finset.mem_Ico] using h0⟩
  · exact ⟨1, Finset.mem_univ _, by simpa [Finset.mem_Ico] using h1⟩
  · exact ⟨2, Finset.mem_univ _, by simpa [Finset.mem_Ico] using h2⟩
end Formalism.ExponentWindows.E.JumpSetWindowBounds

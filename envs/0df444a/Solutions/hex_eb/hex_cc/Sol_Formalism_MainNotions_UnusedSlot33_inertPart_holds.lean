-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.inertPart_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:25:16.983122+00:00
-- url     : https://prove2.me/submissions/e5025b7f-98fe-4a26-9bab-96bacd7c0058

import Mathlib
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Theorems.hex_f9.hex_0e.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_inert_iff_mem_zpowers
import Theorems.hex_74.hex_fc.Thm_Formalism_MainNotions_UnusedSlot33_cc_mem_zpowers_gOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) : InertPart D := by
  intro φ₀ _ h p hp hram hfr 𝔭 h𝔭 hlies
  rw [SlopeTestRemainingChoices.inert_iff_mem_zpowers D p hp hram 𝔭 h𝔭 hlies, hfr]
  exact cc_mem_zpowers_gOf D φ₀ h
end Formalism.MainNotions.UnusedSlot33

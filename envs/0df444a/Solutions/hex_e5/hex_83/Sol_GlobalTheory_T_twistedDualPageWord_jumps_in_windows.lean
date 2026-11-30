-- Prove2me | solution 1 for GlobalTheory.T.twistedDualPageWord_jumps_in_windows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:40:22.066737+00:00
-- url     : https://prove2.me/submissions/b41f61b3-9711-40d5-97af-d0f8c554a43f

import Mathlib
import Definitions.hex_b8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordJumpsInWindows
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_91.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordJumpsInWindowsStatement
import Theorems.hex_8b.hex_56.Thm_GlobalTheory_HTW_pageWord_T1_and_J1_mem_window_of_roomy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG), Roomy L C → (pageWord L j ε τ φ).T1 ∧ ∀ i, ∀ u ∈ (pageWord L j ε τ φ).J1 i, -((pageWord L j ε τ φ).Mi i : ℤ) ≤ u ∧ u ≤ (pageWord L j ε τ φ).hi i := by
  first | exact @GlobalTheory.HTW.pageWord_T1_and_J1_mem_window_of_roomy | exact GlobalTheory.HTW.pageWord_T1_and_J1_mem_window_of_roomy | (intros; apply GlobalTheory.HTW.pageWord_T1_and_J1_mem_window_of_roomy <;> assumption)
end _root_.GlobalTheory.T

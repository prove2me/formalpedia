-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.llPos_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:15:44.509033+00:00
-- url     : https://prove2.me/submissions/f92da045-6629-4db1-89bf-80fc6d54aec2

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_8e.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)

theorem solution (j : ℤ) (l : ℕ) (hl : l < (Fr.LLset j).card) : llPos Fr j l ∈ Fr.LLset j := by
  unfold llPos
  have hl' : l < ((Fr.LLset j).sort (· ≤ ·)).length := by simpa using hl
  rw [List.getD_eq_getElem _ _ hl']
  exact (Finset.mem_sort _).1 (List.getElem_mem hl')


-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot38.lifting_lemma_of_literature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:22:56.439682+00:00
-- url     : https://prove2.me/submissions/6a18bc08-c08e-416f-aaa9-ab7bc65aedcd

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot38
open Formalism.BasicNotions.V1 IsLocalRing MvPowerSeries Filter
open scoped Classical
open MvPowerSeries IsLocalRing Filter
namespace Formalism.MainNotions.UnusedSlot38
theorem _root_.solution {D : Formalism.BasicNotions.D7} {V : Formalism.BasicNotions.VData D} (h : Conclusion5 D V) (P : LiftProb)
    (hL : LitG P) :
    RelativePresentation P ∧ (Split P → (FlagPairsPresentation P ∧ FiniteGroupPresentation P) ∧ TorusPairs P ∧ TorusPairsMultiplierVariant P) := by
  obtain ⟨ha, hb, hc, hs⟩ := h
  obtain ⟨⟨h1, h2, h3⟩, hC⟩ := hs P hL
  refine ⟨ha P h1 h2 h3, fun hS => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hC hS
  exact ⟨hb P hS c1 c2 c3, hc P hS c1⟩
end Formalism.MainNotions.UnusedSlot38

-- Prove2me | solution 1 for GlobalTheory.RightTranslationL2Continuity.lt_toReal_of_ofReal_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:08.507277+00:00
-- url     : https://prove2.me/submissions/0e2cbd6e-af71-4701-bf09-2b8dd2b37298

import Mathlib
import Definitions.hex_ef.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainFlowIntegralIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.RightTranslationL2Continuity
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
namespace GlobalTheory.RightTranslationL2Continuity
theorem _root_.solution {a : ℝ} {b : ℝ≥0∞} (hb : b ≠ ∞) (h : ENNReal.ofReal a < b) :
    a < b.toReal := by
  have h1 : (ENNReal.ofReal a).toReal < b.toReal := ENNReal.toReal_strict_mono hb h
  rw [ENNReal.toReal_ofReal'] at h1
  exact lt_of_le_of_lt (le_max_left _ _) h1
end GlobalTheory.RightTranslationL2Continuity

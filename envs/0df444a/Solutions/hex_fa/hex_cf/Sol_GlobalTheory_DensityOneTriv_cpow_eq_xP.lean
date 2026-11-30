-- Prove2me | solution 1 for GlobalTheory.DensityOneTriv.cpow_eq_xP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:38:47.88822+00:00
-- url     : https://prove2.me/submissions/5e18bd67-5b2b-4004-bce7-ed4e9228030f

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Host (HChar)
noncomputable section
open GlobalTheory GlobalTheory.DensityOneTriv
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.DensityOneTriv
theorem _root_.solution (s : ℝ) (P : HeightOneSpectrum (𝓞 L)) :
    ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ (-(s : ℂ)) = ((xP s P : ℝ) : ℂ) := by
  unfold xP
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rfl
end GlobalTheory.DensityOneTriv

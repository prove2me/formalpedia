-- Prove2me | solution 1 for GlobalTheory.KroneckerCongruence.hahnSeriesCoeffRingHomMap_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:45.139911+00:00
-- url     : https://prove2.me/submissions/a581f0ff-c5cb-433c-b848-fa3ad5dab160

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
namespace GlobalTheory.KroneckerCongruence
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : HahnSeries ℚ R) (r : ℚ) :
    (hahnSeriesCoeffRingHomMap f x).coeff r = f (x.coeff r) := HahnSeries.map_coeff x f r
end GlobalTheory.KroneckerCongruence

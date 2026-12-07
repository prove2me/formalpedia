-- Prove2me | solution 2 for GlobalTheory.KroneckerCongruence.hahnSeriesCoeffRingHomMap_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:20:51.593831+00:00
-- url     : https://prove2.me/submissions/359c7d1d-e88b-4fef-b0d0-943eaecdef05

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
theorem solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : HahnSeries ℚ R) (r : ℚ) :
    (hahnSeriesCoeffRingHomMap f x).coeff r = f (x.coeff r) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

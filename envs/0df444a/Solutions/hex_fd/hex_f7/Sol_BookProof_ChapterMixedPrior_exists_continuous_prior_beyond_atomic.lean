-- Prove2me | solution 1 for BookProof.ChapterMixedPrior.exists_continuous_prior_beyond_atomic
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:05:41.112195+00:00
-- url     : https://prove2.me/submissions/d645677e-418f-4400-b87e-b8b1cfc0078c

-- Generated from ChapterMixedPrior.lean — solution of BookProof.ChapterMixedPrior.exists_continuous_prior_beyond_atomic
import Mathlib
import Definitions.hex_73.hex_ad.Def_ChapterMixedPrior
import Theorems.hex_84.hex_01.Thm_BookProof_ChapterMixedPrior_atomless_prior_not_purelyAtomic
import Theorems.hex_6a.hex_2d.Thm_BookProof_ChapterMixedPrior_noAtoms_normalizedContinuousPart
import Theorems.hex_c9.hex_9a.Thm_BookProof_ChapterMixedPrior_isProbabilityMeasure_normalizedContinuousPart
import Definitions.hex_f2.hex_78.Def_ChapterAtomicDecomposition
open BookProof.ChapterMixedPrior



open MeasureTheory ProbabilityTheory


open BookProof.ChapterAtomicDecomposition

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

set_option maxHeartbeats 1000000 in
theorem solution (mu : Measure X) [IsProbabilityMeasure mu]
    (h : ¬ IsPurelyAtomic mu) :
    ∃ nu : Measure X, IsProbabilityMeasure nu ∧ NullSingletonClass nu ∧ ¬ IsPurelyAtomic nu := by

  haveI hpm : IsProbabilityMeasure (normalizedContinuousPart mu) :=
    isProbabilityMeasure_normalizedContinuousPart mu h
  haveI hns : NullSingletonClass (normalizedContinuousPart mu) :=
    noAtoms_normalizedContinuousPart mu
  exact ⟨normalizedContinuousPart mu, hpm, hns,
    atomless_prior_not_purelyAtomic _⟩

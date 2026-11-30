-- Prove2me | solution 1 for GlobalTheory.OddThetaNorm.setAverage_eq_of_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:20:28.558572+00:00
-- url     : https://prove2.me/submissions/95c456c9-aa31-4b1a-9b2c-c1f24bea36bf

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators UpperHalfPlane Real Pointwise
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.OddThetaNorm
namespace GlobalTheory.OddThetaNorm
theorem _root_.solution {Λ : AddSubgroup ℂ} [Countable Λ] {s t : Set ℂ}
    (hs : IsAddFundamentalDomain Λ s volume) (ht : IsAddFundamentalDomain Λ t volume)
    {f : ℂ → ℝ} (hf : ∀ ω ∈ Λ, ∀ z, f (z + ω) = f z) : ⨍ z in s, f z = ⨍ z in t, f z := by
  rw [setAverage_eq, setAverage_eq, Measure.real, Measure.real, hs.measure_eq ht,
    hs.setIntegral_eq ht fun g x => by
      rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm, hf _ g.2]]
end GlobalTheory.OddThetaNorm

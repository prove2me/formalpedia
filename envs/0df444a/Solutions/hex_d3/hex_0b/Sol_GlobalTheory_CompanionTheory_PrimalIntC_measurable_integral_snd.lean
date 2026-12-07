-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.measurable_integral_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:03.951326+00:00
-- url     : https://prove2.me/submissions/3f3d44aa-6db9-4bc0-9a97-4761d4c02153

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC
namespace GlobalTheory.CompanionTheory.PrimalIntC
theorem _root_.solution {R : Type*} [MeasurableSpace R] (A : R → ℂ → ℂ)
    (hA : Measurable fun q : R × ℂ => A q.1 q.2) :
    Measurable fun r => ∫ y : ℂ, A r y :=
  (hA.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
end GlobalTheory.CompanionTheory.PrimalIntC

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.weightFive_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:02.486551+00:00
-- url     : https://prove2.me/submissions/e3b8f43e-fa7f-482f-a64b-b2b9ad4e3230

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC
namespace GlobalTheory.CompanionTheory.ParsC
theorem _root_.solution (y : V2) : 0 ≤ w5 y := by unfold w5; positivity
end GlobalTheory.CompanionTheory.ParsC

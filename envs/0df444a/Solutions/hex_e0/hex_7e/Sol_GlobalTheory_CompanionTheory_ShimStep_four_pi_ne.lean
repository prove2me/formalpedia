-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ShimStep.four_pi_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:42.236741+00:00
-- url     : https://prove2.me/submissions/3955b482-e503-43d3-b465-b8709e809454

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShimStep
namespace GlobalTheory.CompanionTheory.ShimStep
theorem _root_.solution : (4 * π : ℂ) ≠ 0 := by
  have := Real.pi_pos
  exact_mod_cast (by positivity : (4 * π : ℝ) ≠ 0)
end GlobalTheory.CompanionTheory.ShimStep

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ShimStep.abs_exp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:34.194578+00:00
-- url     : https://prove2.me/submissions/9cbca5f3-bee0-4d83-a761-69dbcd7a642f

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
theorem _root_.solution (C u : ℝ) (hu : 0 ≤ u) :
    C * Real.exp (C * u) ≤ |C| * Real.exp (|C| * u) := by
  apply mul_le_mul (le_abs_self C) _ (Real.exp_pos _).le (abs_nonneg C)
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) hu)
end GlobalTheory.CompanionTheory.ShimStep

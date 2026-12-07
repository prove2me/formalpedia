-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecJC.measurable_ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:47.754484+00:00
-- url     : https://prove2.me/submissions/2504864b-164e-4e5d-ae21-f344e1f07a09

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_71.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightTranslate
import Definitions.hex_9a.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumeSingularMatricesZero
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv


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
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecJC
namespace GlobalTheory.CompanionTheory.SecJC
theorem _root_.solution (n : ℤ) : Measurable (ph n) := by
  have h : Measurable (fun z : ℂ => z / (‖z‖ : ℂ)) :=
    measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)
  cases n with
  | ofNat m =>
    have e : ph (Int.ofNat m) = fun z : ℂ => (z / (‖z‖ : ℂ)) ^ m := by
      funext z
      exact zpow_natCast _ m
    rw [e]
    exact h.pow_const m
  | negSucc m =>
    have e : ph (Int.negSucc m) = fun z : ℂ => ((z / (‖z‖ : ℂ)) ^ (m + 1))⁻¹ := by
      funext z
      exact zpow_negSucc _ m
    rw [e]
    exact (h.pow_const (m + 1)).inv
end GlobalTheory.CompanionTheory.SecJC

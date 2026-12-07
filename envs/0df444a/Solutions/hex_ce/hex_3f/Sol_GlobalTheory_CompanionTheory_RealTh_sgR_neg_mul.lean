-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealTh.sgR_neg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:25.111722+00:00
-- url     : https://prove2.me/submissions/36c33e80-18b7-4e38-9dba-784c9e8f9c3c

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_70.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideMore
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTh
namespace GlobalTheory.CompanionTheory.RealTh
theorem _root_.solution (c : ℝ) (hc : c ≠ 0) : sgR (-c) * ((|c|⁻¹ : ℝ) : ℂ) = -(c : ℂ)⁻¹ := by
  unfold sgR
  rcases lt_or_gt_of_ne hc with h | h
  · rw [if_pos (by linarith), abs_of_neg h]
    push_cast
    rw [inv_neg]
    ring
  · rw [if_neg (by linarith), abs_of_pos h]
    push_cast
    ring
end GlobalTheory.CompanionTheory.RealTh
